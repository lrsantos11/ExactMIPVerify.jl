# Implementation of Stefan Szeider (CP 2026), "VIPR Certificate Construction from Black-Box ILP Solvers"
# (VORC: VIPR Oracle Construction — cascaded continued-fraction rationalization, LHS repair,
# certified root bound propagation, CP node pruning, reliability/strong branching, DFS + backjumping,
# and Best-First B&B proof synthesis over any JuMP LP/MIP black-box oracle such as HiGHS).

"""
    VORC_CASCADE_DENOMS

The 13 denominator bounds `10^6, 10^7, ..., 10^18` used by Szeider (CP 2026, Section 4.3) for
cascaded continued-fraction rationalization of floating-point LP dual multipliers.
"""
const VORC_CASCADE_DENOMS = Int64[
  1_000_000,
  10_000_000,
  100_000_000,
  1_000_000_000,
  10_000_000_000,
  100_000_000_000,
  1_000_000_000_000,
  10_000_000_000_000,
  100_000_000_000_000,
  1_000_000_000_000_000,
  10_000_000_000_000_000,
  100_000_000_000_000_000,
  1_000_000_000_000_000_000,
]

const _VORC_INT_TOL = 1e-6
const _VORC_TIGHT_INT_TOL = 1e-12
const _VORC_RELIABILITY_THRESH = 5
const _VORC_MAX_STRONG_CANDS = 5
const _VORC_RELIABILITY_MU = 0.2

"""
    continued_fraction_rational(x::Real, max_denom::Integer) -> ExactRational

Approximate finite floating-point scalar `x` by a reduced rational `p // q` with `1 <= q <= max_denom`
using the classical bounded-denominator continued-fraction recurrence in `Int128` arithmetic
(Szeider 2026, Section 4.1; Gleixner & Steffy 2020).
"""
function continued_fraction_rational(x_in::Real, max_denom_in::Integer)
  x = Float64(x_in)
  isfinite(x) || throw(ArgumentError("continued_fraction_rational: input must be finite, got $x"))
  max_denom_in >= 1 || throw(ArgumentError("max_denom must be >= 1, got $max_denom_in"))
  iszero(x) && return zero(ExactRational)

  sgn = x < 0.0 ? Int128(-1) : Int128(1)
  ax = abs(x)
  # Fall back to exact decimal parsing if magnitude exceeds Int64 range
  ax > 4.0e18 && return _to_exact_rational(x)

  max_d = Int128(max_denom_in)
  p0, q0 = Int128(0), Int128(1)
  p1, q1 = Int128(1), Int128(0)
  val = ax

  while true
    a = floor(Int128, val)
    mp, ov_p1 = Base.Checked.mul_with_overflow(a, p1)
    ov_p1 && break
    p2, ov_p2 = Base.Checked.add_with_overflow(mp, p0)
    ov_p2 && break

    mq, ov_q1 = Base.Checked.mul_with_overflow(a, q1)
    ov_q1 && break
    q2, ov_q2 = Base.Checked.add_with_overflow(mq, q0)
    ov_q2 && break

    q2 > max_d && break

    p0, q0 = p1, q1
    p1, q1 = p2, q2

    frac = val - Float64(a)
    frac < 1e-15 && break
    val = 1.0 / frac
    val > 1e15 && break
  end

  q1 == 0 && return zero(ExactRational)
  return BigInt(sgn * p1) // BigInt(q1)
end

@inline function _vorc_suitability_sign(lam::ExactRational, sense::Char)
  iszero(lam) && return 0
  sense == 'E' && return 0
  if sense == 'G'
    return lam > 0 ? 1 : -1
  else # 'L'
    return lam > 0 ? -1 : 1
  end
end

"""
    VORCStats

Execution and certificate compactness statistics collected during Szeider `VORC` proof synthesis.
"""
mutable struct VORCStats
  num_bnb_nodes::Int
  num_lp_solves::Int
  num_lin_steps::Int
  num_rnd_steps::Int
  num_asm_steps::Int
  num_uns_steps::Int
  num_propagated_bounds::Int
  num_cp_domain_pruned::Int
  num_cp_bound_pruned::Int
  num_backjumps::Int
  quick_count::Int
  cascade_count::Int
  max_cascade_denom::Int64
end

VORCStats() = VORCStats(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, Int64(0))

"""
    VORCResult

Complete result of `synthesize_vipr`, containing the populated `VIPRBuilder`, certified status
(`:optimal_certified` or `:infeasible_certified`), exact objective value (including `c0`),
exact rational primal witness (for optimal instances), synthesis statistics, and optional
`VIPRVerifyReport` from independent `verify_vipr` checking.
"""
struct VORCResult
  status::Symbol
  builder::VIPRBuilder
  obj_exact::ExactRational
  x_exact::Union{Nothing, Vector{ExactRational}}
  final_der_index::Int
  stats::VORCStats
  verification::Union{Nothing, VIPRVerifyReport}
end

function Base.show(io::IO, r::VORCResult)
  nd = length(r.builder.derivations)
  v_ok =
    r.verification === nothing ? "unverified" : (r.verification.is_valid ? "VERIFIED" : "INVALID")
  print(
    io,
    "VORCResult($(r.status), obj=$(Float64(r.obj_exact)), nodes=$(r.stats.num_bnb_nodes), ",
    "ders=$nd [lin=$(r.stats.num_lin_steps), rnd=$(r.stats.num_rnd_steps), ",
    "asm=$(r.stats.num_asm_steps), uns=$(r.stats.num_uns_steps)], $v_ok)",
  )
end

# Core Section 4 unified {lin} derivation: exact linear combination + free-var elimination + LHS repair + suitability
function _vorc_derive_lin_core(
  vb::VIPRBuilder,
  rat_mults_in::Dict{Int, ExactRational},
  target_lhs::Dict{Int, ExactRational},
  target_sense::Char,
  bound_map::Vector{Tuple{Int, Int}}, # 1-based var j => (lb_idx0, ub_idx0), -1 if absent
)
  rat_mults = Dict{Int, ExactRational}(k => v for (k, v) in rat_mults_in if !iszero(v))
  isempty(rat_mults) && return nothing

  # Step 1: Compute exact LHS and RHS
  lhs = Dict{Int, ExactRational}()
  rhs = zero(ExactRational)
  for (idx0, lam) in rat_mults
    con = _get_vipr_con(vb, idx0)
    for (j, aij) in con.coeffs
      nv = get(lhs, j, zero(ExactRational)) + lam * aij
      iszero(nv) ? delete!(lhs, j) : (lhs[j] = nv)
    end
    rhs += lam * con.rhs
  end

  # Step 2: Free / missing-bound constraint elimination (up to 50 rounds)
  for _round = 1:50
    elim_vars = Tuple{Int, ExactRational}[]
    all_vars = union(keys(lhs), keys(target_lhs))
    for j in all_vars
      deficit = get(target_lhs, j, zero(ExactRational)) - get(lhs, j, zero(ExactRational))
      iszero(deficit) && continue
      (lb_i, ub_i) = bound_map[j]
      has_bnd = if target_sense == 'G'
        deficit > 0 ? (lb_i >= 0) : (ub_i >= 0)
      else
        deficit < 0 ? (lb_i >= 0) : (ub_i >= 0)
      end
      !has_bnd && push!(elim_vars, (j, deficit))
    end
    isempty(elim_vars) && break

    for (j, _) in elim_vars
      # Recompute current deficit since previous adjustments in this round may have altered lhs[j]
      deficit = get(target_lhs, j, zero(ExactRational)) - get(lhs, j, zero(ExactRational))
      iszero(deficit) && continue
      best_idx = -1
      best_coeff = zero(ExactRational)
      best_weight = NEG_INF
      for (idx0, lam) in rat_mults
        iszero(lam) && continue
        con = _get_vipr_con(vb, idx0)
        aij = get(con.coeffs, j, zero(ExactRational))
        if !iszero(aij)
          w = abs(lam * aij)
          if w > best_weight
            best_weight = w
            best_idx = idx0
            best_coeff = aij
          end
        end
      end
      best_idx < 0 && return nothing
      adj = deficit / best_coeff
      con = _get_vipr_con(vb, best_idx)
      for (v, cv) in con.coeffs
        nv = get(lhs, v, zero(ExactRational)) + adj * cv
        iszero(nv) ? delete!(lhs, v) : (lhs[v] = nv)
      end
      rhs += adj * con.rhs
      new_m = get(rat_mults, best_idx, zero(ExactRational)) + adj
      iszero(new_m) ? delete!(rat_mults, best_idx) : (rat_mults[best_idx] = new_m)
    end
  end

  # Step 3: LHS Repair via node-effective variable bounds (Section 4.2)
  repairs = Tuple{Int, ExactRational}[]
  for (j, t_coeff) in target_lhs
    d = t_coeff - get(lhs, j, zero(ExactRational))
    !iszero(d) && push!(repairs, (j, d))
  end
  for (j, l_coeff) in lhs
    if !haskey(target_lhs, j) && !iszero(l_coeff)
      push!(repairs, (j, -l_coeff))
    end
  end

  for (j, deficit) in repairs
    (lb_i, ub_i) = bound_map[j]
    con_idx = if target_sense == 'G'
      deficit > 0 ? lb_i : ub_i
    else
      deficit < 0 ? lb_i : ub_i
    end
    con_idx < 0 && return nothing
    new_m = get(rat_mults, con_idx, zero(ExactRational)) + deficit
    iszero(new_m) ? delete!(rat_mults, con_idx) : (rat_mults[con_idx] = new_m)
    nv = get(lhs, j, zero(ExactRational)) + deficit
    iszero(nv) ? delete!(lhs, j) : (lhs[j] = nv)
    rhs += deficit * _get_vipr_con(vb, con_idx).rhs
  end

  # Step 4: Exact LHS verification
  lhs == target_lhs || return nothing
  isempty(rat_mults) && return nothing

  # Step 5: Suitability verification (Section 4.4)
  for (idx0, lam) in rat_mults
    con = _get_vipr_con(vb, idx0)
    s = _vorc_suitability_sign(lam, con.sense)
    (target_sense == 'G' && s < 0) && return nothing
    (target_sense == 'L' && s > 0) && return nothing
  end

  terms =
    Tuple{Int, ExactRational}[(idx0, rat_mults[idx0]) for idx0 in sort!(collect(keys(rat_mults)))]
  return (lhs, rhs, terms)
end

function _vorc_cascade_rationalize(
  attempt_fn::Function,
  float_mults::Dict{Int, Float64};
  denoms::AbstractVector{Int64} = VORC_CASCADE_DENOMS,
)
  for (level, max_d) in enumerate(denoms)
    rat_mults = Dict{Int, ExactRational}()
    for (idx0, val) in float_mults
      isfinite(val) || continue
      r = continued_fraction_rational(val, max_d)
      !iszero(r) && (rat_mults[idx0] = r)
    end
    isempty(rat_mults) && continue
    res = attempt_fn(rat_mults)
    res !== nothing && return (res, level, max_d)
  end
  return nothing
end

function _vorc_default_bound_map(vb::VIPRBuilder)
  n = length(vb.em.c)
  bm = Vector{Tuple{Int, Int}}(undef, n)
  for j = 1:n
    bm[j] = (get(vb.var_lb_to_vipr, j, -1), get(vb.var_ub_to_vipr, j, -1))
  end
  return bm
end

function _is_obj_rnd_applicable(em::ExactModel, lhs::Dict{Int, ExactRational})
  for (j, c) in lhs
    iszero(c) && continue
    (em.is_integer[j] && denominator(c) == 1) || return false
  end
  return true
end

"""
    vorc_derive_bound(
      vb::VIPRBuilder,
      float_duals::Dict{Int, Float64};
      bound_map = nothing,
      pruning_target = nothing,
      denoms = VORC_CASCADE_DENOMS,
    )

Translate floating-point LP dual multipliers `float_duals` (indexed by 0-based VIPR constraint index,
with sign convention `>= 0` on `'G'` rows for `:min` and `<= 0` on `'G'` rows for `:max`) into an
exact verified `{ lin }` bound step (plus `{ rnd }` applicability flag) via Szeider's 13-level
cascaded continued-fraction rationalization. Returns `nothing` if all levels fail.
"""
function vorc_derive_bound(
  vb::VIPRBuilder,
  float_duals::Dict{Int, Float64};
  bound_map::Union{Nothing, Vector{Tuple{Int, Int}}} = nothing,
  pruning_target::Union{Nothing, ExactRational} = nothing,
  denoms::AbstractVector{Int64} = VORC_CASCADE_DENOMS,
)
  em = vb.em
  n = length(em.c)
  bm = bound_map === nothing ? _vorc_default_bound_map(vb) : bound_map
  target_sense = em.objsense == :max ? 'L' : 'G'
  obj_terms = Dict{Int, ExactRational}(j => em.c[j] for j = 1:n if !iszero(em.c[j]))

  casc = _vorc_cascade_rationalize(float_duals; denoms = denoms) do rat_duals
    core = _vorc_derive_lin_core(vb, rat_duals, obj_terms, target_sense, bm)
    core === nothing && return nothing
    (lhs, rhs, terms) = core
    rnd_app = _is_obj_rnd_applicable(em, lhs)
    if pruning_target !== nothing
      eff_rhs = if rnd_app
        target_sense == 'G' ? (ceil(BigInt, rhs) // BigInt(1)) : (floor(BigInt, rhs) // BigInt(1))
      else
        rhs
      end
      meets = em.objsense == :max ? (eff_rhs <= pruning_target) : (eff_rhs >= pruning_target)
      meets || return nothing
    end
    return (target_sense, lhs, rhs, terms, rnd_app)
  end
  return casc
end

function _vorc_determine_combo_sense(vb::VIPRBuilder, mults::Dict{Int, ExactRational})
  all_nonneg = true
  all_nonpos = true
  any_pos = false
  any_neg = false
  for (idx0, lam) in mults
    con = _get_vipr_con(vb, idx0)
    s = _vorc_suitability_sign(lam, con.sense)
    if s > 0
      all_nonpos = false
      any_pos = true
    elseif s < 0
      all_nonneg = false
      any_neg = true
    end
  end
  (all_nonneg && any_pos) && return 'G'
  (all_nonpos && any_neg) && return 'L'
  return nothing
end

"""
    vorc_derive_farkas(
      vb::VIPRBuilder,
      float_farkas::Dict{Int, Float64};
      bound_map = nothing,
      denoms = VORC_CASCADE_DENOMS,
    )

Translate a floating-point Farkas ray `float_farkas` into an exact `{ lin }` absurdity (`0 >= beta > 0`
or `0 <= beta < 0`) via Szeider's 13-level cascaded rationalization, testing both `+rat_farkas` and
`-rat_farkas` at each cascade level. Returns `nothing` if all levels fail.
"""
function vorc_derive_farkas(
  vb::VIPRBuilder,
  float_farkas::Dict{Int, Float64};
  bound_map::Union{Nothing, Vector{Tuple{Int, Int}}} = nothing,
  denoms::AbstractVector{Int64} = VORC_CASCADE_DENOMS,
)
  bm = bound_map === nothing ? _vorc_default_bound_map(vb) : bound_map
  empty_target = Dict{Int, ExactRational}()

  casc = _vorc_cascade_rationalize(float_farkas; denoms = denoms) do rat_farkas
    neg_farkas = Dict{Int, ExactRational}(k => -v for (k, v) in rat_farkas)
    for cand in (rat_farkas, neg_farkas)
      csense = _vorc_determine_combo_sense(vb, cand)
      csense === nothing && continue
      core = _vorc_derive_lin_core(vb, cand, empty_target, csense, bm)
      core === nothing && continue
      (lhs, rhs, terms) = core
      if (csense == 'G' && rhs > 0) || (csense == 'L' && rhs < 0)
        return (csense, lhs, rhs, terms)
      end
    end
    return nothing
  end
  return casc
end

# ---------------------------------------------------------------------------
# Explicit-Bound JuMP Black-Box LP Oracle (Szeider 2026, Section 3, p. 4)
# ---------------------------------------------------------------------------

mutable struct _VORCOracle
  vb::VIPRBuilder
  lp_optimizer::Any
  model::Model
  vars::Vector{VariableRef}
  cref_map::Dict{Int, ConstraintRef} # 0-based VIPR constraint index => explicit LP ConstraintRef
  branch_stack::Vector{Tuple{Int, ConstraintRef}}
end

function _default_vorc_lp_optimizer()
  return optimizer_with_attributes(
    HiGHS.Optimizer,
    "presolve" => "off",
    "solver" => "simplex",
    "simplex_strategy" => 1,
    "primal_feasibility_tolerance" => 1e-9,
    "dual_feasibility_tolerance" => 1e-9,
  )
end

function _add_explicit_vipr_con!(model::Model, vars::Vector{VariableRef}, con::_VIPRCon)
  expr = AffExpr(0.0)
  for (j, aij) in con.coeffs
    add_to_expression!(expr, Float64(aij), vars[j])
  end
  r = Float64(con.rhs)
  if con.sense == 'G'
    return @constraint(model, expr >= r)
  elseif con.sense == 'L'
    return @constraint(model, expr <= r)
  else
    return @constraint(model, expr == r)
  end
end

function _VORCOracle(vb::VIPRBuilder, lp_opt_in)
  lp_opt = lp_opt_in === nothing ? _default_vorc_lp_optimizer() : lp_opt_in
  em = vb.em
  n = length(em.c)
  m = Model(lp_opt)
  set_silent(m)
  # Szeider Section 3: all variables are free internally; bounds are explicit constraint rows!
  vars = [@variable(m) for _ = 1:n]
  cref_map = Dict{Int, ConstraintRef}()
  for (k, con) in enumerate(vb.base_cons)
    cref_map[k - 1] = _add_explicit_vipr_con!(m, vars, con)
  end
  obj_e = AffExpr(0.0)
  for j = 1:n
    !iszero(em.c[j]) && add_to_expression!(obj_e, Float64(em.c[j]), vars[j])
  end
  if em.objsense == :max
    @objective(m, Max, obj_e)
  else
    @objective(m, Min, obj_e)
  end
  return _VORCOracle(vb, lp_opt, m, vars, cref_map, Tuple{Int, ConstraintRef}[])
end

function _oracle_add_permanent_con!(orac::_VORCOracle, idx0::Int)
  con = _get_vipr_con(orac.vb, idx0)
  orac.cref_map[idx0] = _add_explicit_vipr_con!(orac.model, orac.vars, con)
  return nothing
end

function _oracle_push_branch!(orac::_VORCOracle, asm_idx0::Int)
  con = _get_vipr_con(orac.vb, asm_idx0)
  cref = _add_explicit_vipr_con!(orac.model, orac.vars, con)
  orac.cref_map[asm_idx0] = cref
  push!(orac.branch_stack, (asm_idx0, cref))
  return nothing
end

function _oracle_pop_branch!(orac::_VORCOracle)
  (asm_idx0, cref) = pop!(orac.branch_stack)
  delete!(orac.cref_map, asm_idx0)
  delete(orac.model, cref)
  return nothing
end

# Auxiliary bounded Farkas LP over active node constraints whenever direct MOI Farkas extraction is unavailable
function _solve_auxiliary_farkas(orac::_VORCOracle)
  vb = orac.vb
  n = length(vb.em.c)
  act_idxs = sort!(collect(keys(orac.cref_map)))
  m_act = length(act_idxs)

  flp = Model(orac.lp_optimizer)
  set_silent(flp)
  lam = Vector{VariableRef}(undef, m_act)
  for (p, idx0) in enumerate(act_idxs)
    cs = _get_vipr_con(vb, idx0).sense
    if cs == 'G'
      lam[p] = @variable(flp, lower_bound = 0.0, upper_bound = 1.0)
    elseif cs == 'L'
      lam[p] = @variable(flp, lower_bound = -1.0, upper_bound = 0.0)
    else
      lam[p] = @variable(flp, lower_bound = -1.0, upper_bound = 1.0)
    end
  end

  col_exprs = [AffExpr(0.0) for _ = 1:n]
  rhs_obj = AffExpr(0.0)
  for (p, idx0) in enumerate(act_idxs)
    con = _get_vipr_con(vb, idx0)
    for (j, aij) in con.coeffs
      add_to_expression!(col_exprs[j], Float64(aij), lam[p])
    end
    !iszero(con.rhs) && add_to_expression!(rhs_obj, Float64(con.rhs), lam[p])
  end
  for j = 1:n
    @constraint(flp, col_exprs[j] == 0.0)
  end
  @objective(flp, Max, rhs_obj)
  optimize!(flp)

  out = Dict{Int, Float64}()
  if has_values(flp)
    for (p, idx0) in enumerate(act_idxs)
      v = value(lam[p])
      abs(v) > 0.0 && (out[idx0] = v)
    end
  end
  return out
end

function _oracle_solve_lp!(orac::_VORCOracle, stats::VORCStats)
  stats.num_lp_solves += 1
  m = orac.model
  optimize!(m)
  term = termination_status(m)

  if term == MOI.INFEASIBLE || term == MOI.INFEASIBLE_OR_UNBOUNDED
    farkas = Dict{Int, Float64}()
    if dual_status(m) == MOI.INFEASIBILITY_CERTIFICATE && has_duals(m)
      for (idx0, cref) in orac.cref_map
        d = dual(cref)
        abs(d) > 0.0 && (farkas[idx0] = d)
      end
    end
    isempty(farkas) && (farkas = _solve_auxiliary_farkas(orac))
    return (:infeasible, 0.0, Float64[], farkas)
  elseif term == MOI.OPTIMAL || term == MOI.LOCALLY_SOLVED
    primals = Float64[value(v) for v in orac.vars]
    is_max = orac.vb.em.objsense == :max
    duals = Dict{Int, Float64}()
    for (idx0, cref) in orac.cref_map
      # MOI conic dual is >= 0 on Ge and <= 0 on Le regardless of Min/Max; negate for Max ('L' target)
      d = is_max ? -dual(cref) : dual(cref)
      abs(d) > 0.0 && (duals[idx0] = d)
    end
    return (:optimal, objective_value(m), primals, duals)
  else
    error("VORC LP oracle returned unexpected status: $term")
  end
end

# ---------------------------------------------------------------------------
# Certified VIPR Root Bound Propagation (vorc/src/propagate.rs)
# ---------------------------------------------------------------------------

mutable struct _EffVarBound
  has_lb::Bool
  lb_val::ExactRational
  lb_idx0::Int
  has_ub::Bool
  ub_val::ExactRational
  ub_idx0::Int
end

function _init_eff_bounds(vb::VIPRBuilder)
  n = length(vb.em.c)
  eff = Vector{_EffVarBound}(undef, n)
  for j = 1:n
    l_i = get(vb.var_lb_to_vipr, j, -1)
    u_i = get(vb.var_ub_to_vipr, j, -1)
    eff[j] = _EffVarBound(
      l_i >= 0,
      l_i >= 0 ? _get_vipr_con(vb, l_i).rhs : NEG_INF,
      l_i,
      u_i >= 0,
      u_i >= 0 ? _get_vipr_con(vb, u_i).rhs : POS_INF,
      u_i,
    )
  end
  return eff
end

function _eff_to_bound_map(eff::Vector{_EffVarBound})
  return Tuple{Int, Int}[(b.has_lb ? b.lb_idx0 : -1, b.has_ub ? b.ub_idx0 : -1) for b in eff]
end

function _apply_branch_eff!(
  eff::Vector{_EffVarBound},
  j::Int,
  sense::Char,
  rhs::ExactRational,
  idx0::Int,
)
  b = eff[j]
  if sense == 'L'
    if !b.has_ub || rhs < b.ub_val
      eff[j] = _EffVarBound(b.has_lb, b.lb_val, b.lb_idx0, true, rhs, idx0)
    end
  elseif sense == 'G'
    if !b.has_lb || rhs > b.lb_val
      eff[j] = _EffVarBound(true, rhs, idx0, b.has_ub, b.ub_val, b.ub_idx0)
    end
  end
  return nothing
end

"""
    vorc_propagate_bounds!(vb::VIPRBuilder; max_rounds::Int = 10) -> Vector{Tuple{Int, Char, Int}}

Run Szeider's certified root bound propagation directly inside `vb`, emitting assumption-free
`{ lin }` (and `{ rnd }` on integer variables) derivations for every tightened variable bound
and updating `vb.var_lb_to_vipr` / `vb.var_ub_to_vipr`. Returns `(var_j, sense, vipr_idx0)`
for all newly derived bounds.
"""
function vorc_propagate_bounds!(
  vb::VIPRBuilder;
  max_rounds::Int = 10,
  stats::VORCStats = VORCStats(),
)
  em = vb.em
  eff = _init_eff_bounds(vb)
  added = Tuple{Int, Char, Int}[]
  n_base = length(vb.base_cons)

  for _rnd = 1:max_rounds
    changed_in_round = 0
    for con_idx0 = 0:(n_base - 1)
      con = vb.base_cons[con_idx0 + 1]
      # Skip 1-variable box bound rows themselves
      length(con.coeffs) <= 1 && continue

      directions = if con.sense == 'E'
        (('G', true), ('L', false))
      elseif con.sense == 'G'
        (('G', true),)
      else
        (('L', false),)
      end

      for (_, as_ge) in directions
        for (j_piv, a_j) in con.coeffs
          iszero(a_j) && continue
          # Determine whether this row+direction yields an upper or lower bound on x_{j_piv}:
          # If as_ge (sum a_i x_i >= b): a_j > 0 => lower bound on x_j; a_j < 0 => upper bound on x_j.
          # If !as_ge (sum a_i x_i <= b): a_j > 0 => upper bound on x_j; a_j < 0 => lower bound on x_j.
          is_ub = as_ge ? (a_j < 0) : (a_j > 0)
          derived_sense = is_ub ? 'L' : 'G'

          # Check if all other variables k != j_piv have the required cancelling bound
          possible = true
          terms = Tuple{Int, ExactRational}[(con_idx0, one(ExactRational) / a_j)]
          cand_rhs = con.rhs / a_j

          for (k, a_k) in con.coeffs
            k == j_piv && continue
            iszero(a_k) && continue
            mult_k = -(a_k / a_j)
            # For derived_sense == 'G', mult_k > 0 needs 'G' (lb), mult_k < 0 needs 'L' (ub)
            # For derived_sense == 'L', mult_k < 0 needs 'G' (lb), mult_k > 0 needs 'L' (ub)
            need_lb = derived_sense == 'G' ? (mult_k > 0) : (mult_k < 0)
            bk = eff[k]
            if need_lb
              if !bk.has_lb
                possible = false
                break
              end
              push!(terms, (bk.lb_idx0, mult_k))
              cand_rhs += mult_k * bk.lb_val
            else
              if !bk.has_ub
                possible = false
                break
              end
              push!(terms, (bk.ub_idx0, mult_k))
              cand_rhs += mult_k * bk.ub_val
            end
          end
          possible || continue

          final_rhs = if em.is_integer[j_piv]
            is_ub ? (floor(BigInt, cand_rhs) // BigInt(1)) : (ceil(BigInt, cand_rhs) // BigInt(1))
          else
            cand_rhs
          end

          bj = eff[j_piv]
          strictly_tighter =
            is_ub ? (!bj.has_ub || final_rhs < bj.ub_val) : (!bj.has_lb || final_rhs > bj.lb_val)
          strictly_tighter || continue

          # Emit exact {lin} step (merging any duplicate constraint indices cleanly)
          merged_dict = Dict{Int, ExactRational}()
          for (ci, mv) in terms
            nv = get(merged_dict, ci, zero(ExactRational)) + mv
            iszero(nv) ? delete!(merged_dict, ci) : (merged_dict[ci] = nv)
          end
          clean_terms = Tuple{Int, ExactRational}[
            (ci, merged_dict[ci]) for ci in sort!(collect(keys(merged_dict)))
          ]

          dname = "d$(length(vb.derivations))"
          lin_idx0 = add_lincomb!(vb, derived_sense, clean_terms; name = dname)
          stats.num_lin_steps += 1
          use_idx0 = lin_idx0

          if em.is_integer[j_piv] && final_rhs != cand_rhs
            rname = "d$(length(vb.derivations))"
            use_idx0 = add_cg_round!(vb, derived_sense, [(lin_idx0, 1 // 1)]; name = rname)
            stats.num_rnd_steps += 1
          end

          if is_ub
            eff[j_piv] = _EffVarBound(bj.has_lb, bj.lb_val, bj.lb_idx0, true, final_rhs, use_idx0)
            vb.var_ub_to_vipr[j_piv] = use_idx0
          else
            eff[j_piv] = _EffVarBound(true, final_rhs, use_idx0, bj.has_ub, bj.ub_val, bj.ub_idx0)
            vb.var_lb_to_vipr[j_piv] = use_idx0
          end
          stats.num_propagated_bounds += 1
          changed_in_round += 1
          push!(added, (j_piv, derived_sense, use_idx0))
        end
      end
    end
    changed_in_round == 0 && break
  end
  return added
end

# ---------------------------------------------------------------------------
# CP Node Pruning, Branch Variable Selection & Tree Traversals (vorc/src/bnb.rs)
# ---------------------------------------------------------------------------

mutable struct _PseudocostEntry
  down_sum::Float64
  down_cnt::Int
  up_sum::Float64
  up_cnt::Int
end
_PseudocostEntry() = _PseudocostEntry(0.0, 0, 0.0, 0)

function _try_cp_pruning!(
  vb::VIPRBuilder,
  eff::Vector{_EffVarBound},
  z_lin_star::Union{Nothing, ExactRational},
  stats::VORCStats,
)
  em = vb.em
  n = length(em.c)

  # Check 1: Domain infeasibility (lb > ub on any variable)
  for j = 1:n
    bj = eff[j]
    if bj.has_lb && bj.has_ub && bj.lb_val > bj.ub_val
      dname = "d$(length(vb.derivations))"
      idx0 = add_lincomb!(vb, 'G', [(bj.lb_idx0, 1 // 1), (bj.ub_idx0, -1 // 1)]; name = dname)
      stats.num_lin_steps += 1
      stats.num_cp_domain_pruned += 1
      return idx0
    end
  end

  # Check 2: Objective bound directly from effective variable bounds
  z_lin_star === nothing && return nothing
  terms = Tuple{Int, ExactRational}[]
  bnd_sum = zero(ExactRational)
  for j = 1:n
    cj = em.c[j]
    iszero(cj) && continue
    bj = eff[j]
    if em.objsense == :min
      if cj > 0
        bj.has_lb || return nothing
        push!(terms, (bj.lb_idx0, cj))
        bnd_sum += cj * bj.lb_val
      else
        bj.has_ub || return nothing
        push!(terms, (bj.ub_idx0, cj))
        bnd_sum += cj * bj.ub_val
      end
    else
      if cj > 0
        bj.has_ub || return nothing
        push!(terms, (bj.ub_idx0, cj))
        bnd_sum += cj * bj.ub_val
      else
        bj.has_lb || return nothing
        push!(terms, (bj.lb_idx0, cj))
        bnd_sum += cj * bj.lb_val
      end
    end
  end

  isempty(terms) && return nothing
  obj_dict = Dict{Int, ExactRational}(j => em.c[j] for j = 1:n if !iszero(em.c[j]))
  rnd_app = _is_obj_rnd_applicable(em, obj_dict)
  chk = if rnd_app
    em.objsense == :max ? (floor(BigInt, bnd_sum) // BigInt(1)) : (ceil(BigInt, bnd_sum) // BigInt(1))
  else
    bnd_sum
  end
  can_prune = em.objsense == :max ? (chk <= z_lin_star) : (chk >= z_lin_star)
  can_prune || return nothing

  tsense = em.objsense == :max ? 'L' : 'G'
  merged_dict = Dict{Int, ExactRational}()
  for (ci, mv) in terms
    nv = get(merged_dict, ci, zero(ExactRational)) + mv
    iszero(nv) ? delete!(merged_dict, ci) : (merged_dict[ci] = nv)
  end
  clean_terms =
    Tuple{Int, ExactRational}[(ci, merged_dict[ci]) for ci in sort!(collect(keys(merged_dict)))]

  lin_idx0 = add_lincomb!(vb, tsense, clean_terms; name = "d$(length(vb.derivations))")
  stats.num_lin_steps += 1
  final_idx0 = lin_idx0
  if rnd_app && chk != bnd_sum
    final_idx0 =
      add_cg_round!(vb, tsense, [(lin_idx0, 1 // 1)]; name = "d$(length(vb.derivations))")
    stats.num_rnd_steps += 1
  end
  stats.num_cp_bound_pruned += 1
  return final_idx0
end

function _select_branch_var(primals::Vector{Float64}, is_integer::BitVector, tol::Float64)
  best_j = 0
  best_val = 0.0
  best_frac = -1.0
  for j in eachindex(primals)
    is_integer[j] || continue
    v = primals[j]
    f = abs(v - round(v))
    if f > tol && f > best_frac
      best_frac = f
      best_j = j
      best_val = v
    end
  end
  return best_j == 0 ? nothing : (best_j, best_val)
end

function _reliability_branch_select!(
  orac::_VORCOracle,
  primals::Vector{Float64},
  parent_obj::Float64,
  pseudocosts::Dict{Int, _PseudocostEntry},
  stats::VORCStats,
)
  em = orac.vb.em
  cands = Tuple{Int, Float64, Float64}[]
  for j in eachindex(primals)
    em.is_integer[j] || continue
    v = primals[j]
    f = abs(v - round(v))
    f > _VORC_INT_TOL && push!(cands, (j, v, f))
  end
  isempty(cands) && return nothing
  length(cands) == 1 && return (cands[1][1], cands[1][2])

  unrel = Tuple{Int, Float64, Float64}[]
  for c in cands
    pc = get(pseudocosts, c[1], nothing)
    rel =
      pc !== nothing &&
      pc.down_cnt >= _VORC_RELIABILITY_THRESH &&
      pc.up_cnt >= _VORC_RELIABILITY_THRESH
    !rel && push!(unrel, c)
  end
  sort!(unrel; by = x -> x[3], rev = true)
  n_strong = min(length(unrel), _VORC_MAX_STRONG_CANDS)

  for i = 1:n_strong
    (j, val, _) = unrel[i]
    qval = continued_fraction_rational(val, 1_000_000)
    flo = Float64(floor(BigInt, qval))
    chi = Float64(ceil(BigInt, qval))
    fpart = val - floor(val)

    c_dn = @constraint(orac.model, orac.vars[j] <= flo)
    stats.num_lp_solves += 1
    optimize!(orac.model)
    t_dn = termination_status(orac.model)
    dn_infeas = (t_dn == MOI.INFEASIBLE || t_dn == MOI.INFEASIBLE_OR_UNBOUNDED)
    dn_obj = dn_infeas ? 0.0 : objective_value(orac.model)
    delete(orac.model, c_dn)
    dn_infeas && return (j, val)

    c_up = @constraint(orac.model, orac.vars[j] >= chi)
    stats.num_lp_solves += 1
    optimize!(orac.model)
    t_up = termination_status(orac.model)
    up_infeas = (t_up == MOI.INFEASIBLE || t_up == MOI.INFEASIBLE_OR_UNBOUNDED)
    up_obj = up_infeas ? 0.0 : objective_value(orac.model)
    delete(orac.model, c_up)
    up_infeas && return (j, val)

    pc = get!(pseudocosts, j) do
      _PseudocostEntry()
    end
    if fpart > 1e-12
      pc.down_sum += abs(dn_obj - parent_obj) / fpart
      pc.down_cnt += 1
    end
    if (1.0 - fpart) > 1e-12
      pc.up_sum += abs(up_obj - parent_obj) / (1.0 - fpart)
      pc.up_cnt += 1
    end
  end

  best_j, best_val = cands[1][1], cands[1][2]
  best_score = -1.0
  for (j, val, _) in cands
    fpart = val - floor(val)
    pc = get(pseudocosts, j, nothing)
    (q_dn, q_up) = if pc !== nothing && pc.down_cnt > 0 && pc.up_cnt > 0
      ((pc.down_sum / pc.down_cnt) * fpart, (pc.up_sum / pc.up_cnt) * (1.0 - fpart))
    else
      f = min(fpart, 1.0 - fpart)
      (f, f)
    end
    sc = (1.0 - _VORC_RELIABILITY_MU) * min(q_dn, q_up) + _VORC_RELIABILITY_MU * max(q_dn, q_up)
    if sc > best_score
      best_score = sc
      best_j = j
      best_val = val
    end
  end
  return (best_j, best_val)
end

function _emit_node_farkas!(
  orac::_VORCOracle,
  farkas::Dict{Int, Float64},
  bm::Vector{Tuple{Int, Int}},
  stats::VORCStats,
)
  vb = orac.vb
  casc = vorc_derive_farkas(vb, farkas; bound_map = bm)
  if casc === nothing
    alt_farkas = _solve_auxiliary_farkas(orac)
    casc = vorc_derive_farkas(vb, alt_farkas; bound_map = bm)
  end
  casc === nothing &&
    error("VORC Farkas cascaded rationalization failed across all levels 10^6..10^18")
  ((csense, _, _, terms), level, max_d) = casc
  level == 1 ? (stats.quick_count += 1) : (stats.cascade_count += 1)
  stats.max_cascade_denom = max(stats.max_cascade_denom, max_d)
  stats.num_lin_steps += 1
  return add_lincomb!(vb, csense, terms; name = "d$(length(vb.derivations))")
end

function _try_emit_node_bound!(
  vb::VIPRBuilder,
  primals::Vector{Float64},
  duals::Dict{Int, Float64},
  bm::Vector{Tuple{Int, Int}},
  z_lin_star::ExactRational,
  stats::VORCStats,
)
  em = vb.em
  is_int_norm = _select_branch_var(primals, em.is_integer, _VORC_INT_TOL) === nothing
  ptarget = is_int_norm ? z_lin_star : nothing
  casc = vorc_derive_bound(vb, duals; bound_map = bm, pruning_target = ptarget)

  is_int = if is_int_norm && casc === nothing
    if _select_branch_var(primals, em.is_integer, _VORC_TIGHT_INT_TOL) !== nothing
      casc = vorc_derive_bound(vb, duals; bound_map = bm, pruning_target = nothing)
      false
    else
      true
    end
  else
    is_int_norm
  end

  if casc === nothing
    is_int &&
      error("LP solution is integral at node, but dual bound could not certify z* = $z_lin_star")
    return (false, -1)
  end

  ((tsense, _, rhs, terms, rnd_app), level, max_d) = casc
  level == 1 ? (stats.quick_count += 1) : (stats.cascade_count += 1)
  stats.max_cascade_denom = max(stats.max_cascade_denom, max_d)

  lin_idx0 = add_lincomb!(vb, tsense, terms; name = "d$(length(vb.derivations))")
  stats.num_lin_steps += 1
  final_idx0 = lin_idx0
  final_rhs = rhs

  if rnd_app
    new_rhs = tsense == 'G' ? (ceil(BigInt, rhs) // BigInt(1)) : (floor(BigInt, rhs) // BigInt(1))
    if new_rhs != rhs
      final_idx0 =
        add_cg_round!(vb, tsense, [(lin_idx0, 1 // 1)]; name = "d$(length(vb.derivations))")
      stats.num_rnd_steps += 1
      final_rhs = new_rhs
    end
  end

  pruned = em.objsense == :max ? (final_rhs <= z_lin_star) : (final_rhs >= z_lin_star)
  if pruned
    return (true, final_idx0)
  end
  is_int &&
    error("LP solution is integral with bound $final_rhs, contradicting target z* = $z_lin_star")
  return (false, final_idx0)
end

function _emit_unsplit!(
  vb::VIPRBuilder,
  z_lin_star::Union{Nothing, ExactRational},
  left_res::Int,
  left_asm::Int,
  right_res::Int,
  right_asm::Int,
  stats::VORCStats,
)
  em = vb.em
  stats.num_uns_steps += 1
  dname = "d$(length(vb.derivations))"
  if z_lin_star !== nothing
    tsense = em.objsense == :max ? 'L' : 'G'
    return add_unsplit!(
      vb,
      em.c,
      tsense,
      z_lin_star,
      left_res,
      left_asm,
      right_res,
      right_asm;
      name = dname,
    )
  else
    return add_unsplit!(
      vb,
      Dict{Int, ExactRational}(),
      'G',
      one(ExactRational),
      left_res,
      left_asm,
      right_res,
      right_asm;
      name = dname,
    )
  end
end

# DFS B&B solver with Szeider's assumption-independence backjumping
function _vorc_solve_dfs!(
  orac::_VORCOracle,
  eff::Vector{_EffVarBound},
  z_lin_star::Union{Nothing, ExactRational},
  depth::Int,
  max_nodes::Int,
  strong::Bool,
  pseudocosts::Dict{Int, _PseudocostEntry},
  stats::VORCStats,
)
  vb = orac.vb
  em = vb.em
  stats.num_bnb_nodes += 1
  if max_nodes > 0 && stats.num_bnb_nodes > max_nodes
    error("VORC node limit ($max_nodes) reached at depth $depth")
  end

  cp_idx = _try_cp_pruning!(vb, eff, z_lin_star, stats)
  cp_idx !== nothing && return cp_idx

  (st, obj_val, primals, mults) = _oracle_solve_lp!(orac, stats)
  bm = _eff_to_bound_map(eff)

  if st == :infeasible
    return _emit_node_farkas!(orac, mults, bm, stats)
  end

  if z_lin_star === nothing
    # Infeasibility mode: check for unexpected integral point
    if _select_branch_var(primals, em.is_integer, _VORC_INT_TOL) === nothing &&
       _select_branch_var(primals, em.is_integer, _VORC_TIGHT_INT_TOL) === nothing
      error("LP solution at depth $depth is integral, contradicting MIP infeasibility")
    end
  else
    (pruned, pr_idx) = _try_emit_node_bound!(vb, primals, mults, bm, z_lin_star, stats)
    pruned && return pr_idx
  end

  br = if strong
    _reliability_branch_select!(orac, primals, obj_val, pseudocosts, stats)
  else
    _select_branch_var(primals, em.is_integer, _VORC_INT_TOL)
  end
  br === nothing && (br = _select_branch_var(primals, em.is_integer, _VORC_TIGHT_INT_TOL))
  br === nothing && error("No fractional integer variable found for branching at depth $depth")

  (bvar, bval) = br
  qval = continued_fraction_rational(bval, 1_000_000)
  split_lo = floor(BigInt, qval) // BigInt(1)
  split_hi = split_lo + one(ExactRational)

  # Left child: x_bvar <= split_lo
  left_asm = add_assumption!(
    vb,
    Dict(bvar => one(ExactRational)),
    'L',
    split_lo;
    name = "d$(length(vb.derivations))",
  )
  stats.num_asm_steps += 1
  saved_b = eff[bvar]
  _apply_branch_eff!(eff, bvar, 'L', split_lo, left_asm)
  _oracle_push_branch!(orac, left_asm)
  left_res = try
    _vorc_solve_dfs!(orac, eff, z_lin_star, depth + 1, max_nodes, strong, pseudocosts, stats)
  finally
    _oracle_pop_branch!(orac)
    eff[bvar] = saved_b
  end

  # Szeider backjump optimization: if left derivation doesn't depend on left_asm, skip right subtree!
  if !(left_asm in vb.assumptions[left_res + 1])
    stats.num_backjumps += 1
    return left_res
  end

  # Right child: x_bvar >= split_hi
  right_asm = add_assumption!(
    vb,
    Dict(bvar => one(ExactRational)),
    'G',
    split_hi;
    name = "d$(length(vb.derivations))",
  )
  stats.num_asm_steps += 1
  saved_b2 = eff[bvar]
  _apply_branch_eff!(eff, bvar, 'G', split_hi, right_asm)
  _oracle_push_branch!(orac, right_asm)
  right_res = try
    _vorc_solve_dfs!(orac, eff, z_lin_star, depth + 1, max_nodes, strong, pseudocosts, stats)
  finally
    _oracle_pop_branch!(orac)
    eff[bvar] = saved_b2
  end

  if !(right_asm in vb.assumptions[right_res + 1])
    stats.num_backjumps += 1
    return right_res
  end

  return _emit_unsplit!(vb, z_lin_star, left_res, left_asm, right_res, right_asm, stats)
end

# Best-First B&B solver with priority queue and cascading UnsplitSlot resolution (vorc/src/bnb.rs)
struct _BranchSpec
  var::Int
  sense::Char
  rhs::ExactRational
  asm_idx0::Int
end

mutable struct _UnsplitSlot
  left_asm::Int
  right_asm::Int
  left_result::Int  # -1 if pending
  right_result::Int # -1 if pending
  parent_slot::Int  # 0 if root
  parent_is_left::Bool
end

struct _BfsNode
  branches::Vector{_BranchSpec}
  primals::Vector{Float64}
  obj_val::Float64
  priority::Float64
  parent_slot::Int
  is_left::Bool
end

function _heap_push!(heap::Vector{_BfsNode}, node::_BfsNode)
  push!(heap, node)
  i = length(heap)
  while i > 1
    p = i >> 1
    heap[p].priority >= heap[i].priority && break
    heap[p], heap[i] = heap[i], heap[p]
    i = p
  end
  return nothing
end

function _heap_pop!(heap::Vector{_BfsNode})
  top = heap[1]
  last_n = pop!(heap)
  if !isempty(heap)
    heap[1] = last_n
    n = length(heap)
    i = 1
    while true
      l = i << 1
      r = l + 1
      best = i
      (l <= n && heap[l].priority > heap[best].priority) && (best = l)
      (r <= n && heap[r].priority > heap[best].priority) && (best = r)
      best == i && break
      heap[i], heap[best] = heap[best], heap[i]
      i = best
    end
  end
  return top
end

function _cascade_unsplit_slots!(
  slots::Vector{_UnsplitSlot},
  slot_id::Int,
  vb::VIPRBuilder,
  z_lin_star::Union{Nothing, ExactRational},
  stats::VORCStats,
)
  cur = slot_id
  while true
    s = slots[cur]
    (s.left_result >= 0 && s.right_result >= 0) || return -1
    uns_idx =
      _emit_unsplit!(vb, z_lin_star, s.left_result, s.left_asm, s.right_result, s.right_asm, stats)
    s.parent_slot == 0 && return uns_idx
    ps = slots[s.parent_slot]
    if s.parent_is_left
      ps.left_result = uns_idx
    else
      ps.right_result = uns_idx
    end
    (ps.left_result >= 0 && ps.right_result >= 0) || return -1
    cur = s.parent_slot
  end
end

function _bfs_eval_node!(
  orac::_VORCOracle,
  eff::Vector{_EffVarBound},
  z_lin_star::Union{Nothing, ExactRational},
  depth::Int,
  max_nodes::Int,
  stats::VORCStats,
)
  vb = orac.vb
  em = vb.em
  stats.num_bnb_nodes += 1
  if max_nodes > 0 && stats.num_bnb_nodes > max_nodes
    error("VORC node limit ($max_nodes) reached at depth $depth")
  end

  cp_idx = _try_cp_pruning!(vb, eff, z_lin_star, stats)
  cp_idx !== nothing && return (:pruned, cp_idx, Float64[], 0.0)

  (st, obj_val, primals, mults) = _oracle_solve_lp!(orac, stats)
  bm = _eff_to_bound_map(eff)
  if st == :infeasible
    return (:pruned, _emit_node_farkas!(orac, mults, bm, stats), Float64[], 0.0)
  end

  if z_lin_star === nothing
    if _select_branch_var(primals, em.is_integer, _VORC_INT_TOL) === nothing &&
       _select_branch_var(primals, em.is_integer, _VORC_TIGHT_INT_TOL) === nothing
      error("LP solution at depth $depth is integral, contradicting MIP infeasibility")
    end
  else
    (pruned, pr_idx) = _try_emit_node_bound!(vb, primals, mults, bm, z_lin_star, stats)
    pruned && return (:pruned, pr_idx, Float64[], 0.0)
  end

  return (:branch, -1, primals, obj_val)
end

function _vorc_solve_bestfs!(
  orac::_VORCOracle,
  z_lin_star::Union{Nothing, ExactRational},
  max_nodes::Int,
  strong::Bool,
  stats::VORCStats,
)
  vb = orac.vb
  em = vb.em
  prio_fn(o::Float64) = em.objsense == :max ? -o : o
  pseudocosts = Dict{Int, _PseudocostEntry}()
  slots = _UnsplitSlot[]
  heap = _BfsNode[]

  root_eff = _init_eff_bounds(vb)
  (r_kind, r_idx, r_prim, r_obj) = _bfs_eval_node!(orac, root_eff, z_lin_star, 0, max_nodes, stats)
  r_kind == :pruned && return r_idx

  function _expand_node!(
    branches::Vector{_BranchSpec},
    primals::Vector{Float64},
    obj_val::Float64,
    parent_slot::Int,
    parent_is_left::Bool,
  )
    for b in branches
      _oracle_push_branch!(orac, b.asm_idx0)
    end
    local res_root = -1
    try
      br = if strong
        _reliability_branch_select!(orac, primals, obj_val, pseudocosts, stats)
      else
        _select_branch_var(primals, em.is_integer, _VORC_INT_TOL)
      end
      br === nothing && (br = _select_branch_var(primals, em.is_integer, _VORC_TIGHT_INT_TOL))
      br === nothing &&
        error("No fractional integer variable found in BestFS at depth $(length(branches))")
      (bvar, bval) = br
      qval = continued_fraction_rational(bval, 1_000_000)
      split_lo = floor(BigInt, qval) // BigInt(1)
      split_hi = split_lo + one(ExactRational)

      left_asm = add_assumption!(
        vb,
        Dict(bvar => one(ExactRational)),
        'L',
        split_lo;
        name = "d$(length(vb.derivations))",
      )
      stats.num_asm_steps += 1
      right_asm = add_assumption!(
        vb,
        Dict(bvar => one(ExactRational)),
        'G',
        split_hi;
        name = "d$(length(vb.derivations))",
      )
      stats.num_asm_steps += 1

      push!(slots, _UnsplitSlot(left_asm, right_asm, -1, -1, parent_slot, parent_is_left))
      my_slot = length(slots)

      base_eff = _init_eff_bounds(vb)
      for b in branches
        _apply_branch_eff!(base_eff, b.var, b.sense, b.rhs, b.asm_idx0)
      end

      for (is_l, sense_c, rhs_c, asm_c) in
          ((true, 'L', split_lo, left_asm), (false, 'G', split_hi, right_asm))
        child_eff = copy(base_eff)
        _apply_branch_eff!(child_eff, bvar, sense_c, rhs_c, asm_c)
        _oracle_push_branch!(orac, asm_c)
        (ck, cidx, cp, co) = try
          _bfs_eval_node!(orac, child_eff, z_lin_star, length(branches) + 1, max_nodes, stats)
        finally
          _oracle_pop_branch!(orac)
        end
        if ck == :pruned
          is_l ? (slots[my_slot].left_result = cidx) : (slots[my_slot].right_result = cidx)
        else
          cbr = copy(branches)
          push!(cbr, _BranchSpec(bvar, sense_c, rhs_c, asm_c))
          _heap_push!(heap, _BfsNode(cbr, cp, co, prio_fn(co), my_slot, is_l))
        end
      end

      if slots[my_slot].left_result >= 0 && slots[my_slot].right_result >= 0
        res_root = _cascade_unsplit_slots!(slots, my_slot, vb, z_lin_star, stats)
      end
    finally
      for _ = 1:length(branches)
        _oracle_pop_branch!(orac)
      end
    end
    return res_root
  end

  fin = _expand_node!(_BranchSpec[], r_prim, r_obj, 0, true)
  fin >= 0 && return fin

  while !isempty(heap)
    nd = _heap_pop!(heap)
    fin = _expand_node!(nd.branches, nd.primals, nd.obj_val, nd.parent_slot, nd.is_left)
    fin >= 0 && return fin
  end

  error("VORC BestFS queue exhausted before root unsplit completed")
end

# Helper: solve initial MIP via black-box solver when x_star is not supplied
function _solve_initial_mip_oracle(em::ExactModel, mip_optimizer)
  n = length(em.c)
  mip = Model(mip_optimizer)
  set_silent(mip)
  x = Vector{VariableRef}(undef, n)
  for j = 1:n
    v = @variable(mip)
    isfinite(em.lvar[j]) && set_lower_bound(v, Float64(em.lvar[j]))
    isfinite(em.uvar[j]) && set_upper_bound(v, Float64(em.uvar[j]))
    em.is_integer[j] && set_integer(v)
    x[j] = v
  end
  for r in em.lin_rows
    expr = AffExpr(0.0)
    for p in nzrange(em.AT, r)
      add_to_expression!(expr, Float64(em.AT.nzval[p]), x[em.AT.rowval[p]])
    end
    lo, hi = em.lcon[r], em.ucon[r]
    if lo == hi
      @constraint(mip, expr == Float64(lo))
    elseif isfinite(lo) && isfinite(hi)
      @constraint(mip, Float64(lo) <= expr <= Float64(hi))
    elseif isfinite(lo)
      @constraint(mip, expr >= Float64(lo))
    else
      @constraint(mip, expr <= Float64(hi))
    end
  end
  obj_e = AffExpr(Float64(em.c0))
  for j = 1:n
    !iszero(em.c[j]) && add_to_expression!(obj_e, Float64(em.c[j]), x[j])
  end
  em.objsense == :max ? @objective(mip, Max, obj_e) : @objective(mip, Min, obj_e)
  optimize!(mip)

  term = termination_status(mip)
  if term == MOI.INFEASIBLE
    return (:infeasible, nothing)
  elseif has_values(mip)
    return (:optimal, Float64[value(v) for v in x])
  else
    error("Initial black-box MIP oracle failed with status: $term")
  end
end

"""
    synthesize_vipr(
      em::ExactModel;
      x_star = nothing,
      prove_infeasible::Bool = false,
      lp_optimizer = nothing,
      mip_optimizer = HiGHS.Optimizer,
      search::Symbol = :dfs,
      strong_branching::Bool = false,
      propagate::Bool = false,
      max_nodes::Int = 50_000,
      vipr_path::Union{Nothing, AbstractString} = nothing,
      version::AbstractString = "1.1",
      verify::Bool = true,
    ) -> VORCResult

Construct a complete, self-contained `VIPR 1.1` (or `1.0`) optimality or infeasibility certificate
for `em` from a black-box floating-point solver using Stefan Szeider's CP 2026 `VORC` method:
1. Obtains or rationalizes an exact `0 // 1` primal witness `x*` via `rationalize_primal` (solving
   mixed-integer continuous subproblems over `ℚ` automatically, or detecting MIP infeasibility).
2. Optionally runs certified root bound propagation (`propagate = true`) inside the `VIPR` proof.
3. Drives an external branch-and-bound proof tree (`:dfs` with assumption-set backjumping or
   `:bestfs` priority-queue search, with optional reliability/strong branching), translating node
   LP duals and Farkas rays into exact `{ lin }` / `{ rnd }` / `{ asm }` / `{ uns }` steps via
   13-level cascaded continued-fraction rationalization (`10^6 .. 10^18`) and LHS repair.
4. Optionally serializes the certificate to `vipr_path` (`.vipr` or `.vipr.gz`) and independently
   verifies every inference step in exact rational arithmetic via `verify_vipr`.
"""
function synthesize_vipr(
  em::ExactModel;
  x_star = nothing,
  prove_infeasible::Bool = false,
  lp_optimizer = nothing,
  mip_optimizer = HiGHS.Optimizer,
  search::Symbol = :dfs,
  strong_branching::Bool = false,
  propagate::Bool = false,
  max_nodes::Int = 50_000,
  vipr_path::Union{Nothing, AbstractString} = nothing,
  version::AbstractString = "1.1",
  verify::Bool = true,
)
  search in (:dfs, :bestfs) || throw(ArgumentError("search must be :dfs or :bestfs, got $search"))
  isempty(em.indicators) || throw(
    ArgumentError(
      "VIPR 1.0/1.1 specification does not support conditional INDICATORS rows for full optimality equivalence",
    ),
  )

  is_infeas = prove_infeasible
  x_cert = nothing
  z_full_star = zero(ExactRational)
  z_lin_star = nothing

  if !is_infeas
    x_cand = if x_star !== nothing
      x_star
    else
      (st_mip, x_mip) = _solve_initial_mip_oracle(em, mip_optimizer)
      if st_mip == :infeasible
        is_infeas = true
        nothing
      else
        x_mip
      end
    end

    if !is_infeas
      au_raw = audit_primal(em, x_cand)
      if au_raw.is_exact_feasible
        x_cert = _extract_x_vector(em, x_cand)
        z_full_star = au_raw.obj_exact
      else
        rat = rationalize_primal(em, x_cand; lp_optimizer = mip_optimizer)
        rat.audit.is_exact_feasible || error(
          "Could not recover exact 0//1 rational primal witness for SOL section (max_viol = $(rat.audit.max_violation))",
        )
        x_cert = rat.x_exact
        z_full_star = rat.audit.obj_exact
      end
      z_lin_star = z_full_star - em.c0
    end
  end

  vb = VIPRBuilder(em)
  if is_infeas
    set_vipr_infeasible_target!(vb)
  else
    set_vipr_bound_target!(vb; lb = z_full_star, ub = z_full_star)
    add_vipr_solution!(vb, "opt_sol", x_cert)
  end

  stats = VORCStats()
  prop_bounds = propagate ? vorc_propagate_bounds!(vb; stats = stats) : Tuple{Int, Char, Int}[]

  orac = _VORCOracle(vb, lp_optimizer)
  for (_, _, der_idx0) in prop_bounds
    _oracle_add_permanent_con!(orac, der_idx0)
  end

  final_idx0 = if search == :dfs
    eff = _init_eff_bounds(vb)
    pseudocosts = Dict{Int, _PseudocostEntry}()
    _vorc_solve_dfs!(orac, eff, z_lin_star, 0, max_nodes, strong_branching, pseudocosts, stats)
  else
    _vorc_solve_bestfs!(orac, z_lin_star, max_nodes, strong_branching, stats)
  end

  isempty(vb.assumptions[final_idx0 + 1]) || error(
    "Final VORC derivation $final_idx0 has undischarged assumptions: $(vb.assumptions[final_idx0 + 1])",
  )

  vipr_path !== nothing && write_vipr(vipr_path, vb; version = version)

  ver_rep = if verify
    if vipr_path !== nothing
      verify_vipr(vipr_path)
    else
      buf = IOBuffer()
      write_vipr(buf, vb; version = version)
      seekstart(buf)
      verify_vipr(buf)
    end
  else
    nothing
  end

  if ver_rep !== nothing && !ver_rep.is_valid
    error(
      "Generated VORC certificate failed independent verify_vipr check: $(ver_rep.failure_reason)",
    )
  end

  status_sym = is_infeas ? :infeasible_certified : :optimal_certified
  rep_obj = is_infeas ? (em.objsense == :max ? NEG_INF : POS_INF) : z_full_star
  return VORCResult(status_sym, vb, rep_obj, x_cert, final_idx0, stats, ver_rep)
end
