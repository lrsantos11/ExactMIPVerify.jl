# Complete implementation of Neumaier & Shcherbina (Math. Program. 99:283-296, 2004):
# - Section 3: Rigorous objective bounds (exact Q + outward-rounded IntervalArithmetic)
# - Section 4: Rigorous certificates of infeasibility & borderline valid cuts
# - Sections 6 & 7: Safe row aggregation & Rounding Lemma 6.1 (MIR cuts)
# - Section 8: Residual-compensated Generalized Gomory cuts

"""
    SafeBoundReport

Certified global dual bound computed on the raw problem via Neumaier & Shcherbina (2004), Section 3.
"""
struct SafeBoundReport
  is_valid::Bool
  bound_exact::ExactRational
  bound_float::Float64
  interval_enclosure::Interval{Float64}
  max_dual_residual::ExactRational
  unbounded_var_hit::String
  mode::Symbol
end

function Base.show(io::IO, r::SafeBoundReport)
  st = r.is_valid ? "CERTIFIED" : "INVALID_UNBOUNDED_RESIDUAL($(r.unbounded_var_hit))"
  print(
    io,
    "SafeBoundReport($st, bound_float=$(r.bound_float), max_residual=$(Float64(r.max_dual_residual)))",
  )
end

function _rat_to_interval(q::ExactRational)
  if !isfinite(q)
    return q > 0 ? interval(Inf) : interval(-Inf)
  end
  # Rigorous outward enclosure of numerator / denominator via BigFloat -> Interval{Float64}
  num = numerator(q)
  den = denominator(q)
  prec = max(256, ndigits(abs(num); base = 2) + ndigits(den; base = 2) + 64)
  lo_bf = setprecision(BigFloat, prec) do
    setrounding(BigFloat, RoundDown) do
      BigFloat(num) / BigFloat(den)
    end
  end
  hi_bf = setprecision(BigFloat, prec) do
    setrounding(BigFloat, RoundUp) do
      BigFloat(num) / BigFloat(den)
    end
  end
  return interval(Float64(lo_bf, RoundDown), Float64(hi_bf, RoundUp))
end

function _cap_denom_down(q::ExactRational)
  (!isfinite(q) || ndigits(denominator(q); base = 2) <= 128) && return q
  scale = BigInt(1) << 64
  return floor(BigInt, q * scale) // scale
end

function _cap_denom_up(q::ExactRational)
  (!isfinite(q) || ndigits(denominator(q); base = 2) <= 128) && return q
  scale = BigInt(1) << 64
  return ceil(BigInt, q * scale) // scale
end

"""
    propagate_exact_bounds(em::ExactModel; max_passes::Int = 10, tighten_integers::Bool = false)
      -> (lvar_cert::Vector{ExactRational}, uvar_cert::Vector{ExactRational})

Rigorous Feasibility-Based Bound Tightening (FBBT) over `ℚ` on the raw unconditional linear rows
`em.lin_rows` (implementing Neumaier & Shcherbina 2004, Section 3 Remark 1, pp. 288–289).
Every derived bound is mathematically implied by `lcon <= A * x <= ucon` and `lvar <= x <= uvar`
with zero rounding error (using outward dyadic rounding if intermediate denominators exceed 128 bits).
"""
function propagate_exact_bounds(
  em::ExactModel;
  max_passes::Int = 10,
  tighten_integers::Bool = false,
)
  L = copy(em.lvar)
  U = copy(em.uvar)
  for pass = 1:max_passes
    changed = false
    for r in em.lin_rows
      lr = em.lcon[r]
      ur = em.ucon[r]
      (!isfinite(lr) && !isfinite(ur)) && continue
      rng = nzrange(em.AT, r)
      isempty(rng) && continue

      n_min_inf = 0
      only_min_p = 0
      sum_min = zero(ExactRational)

      n_max_inf = 0
      only_max_p = 0
      sum_max = zero(ExactRational)

      for p in rng
        j = em.AT.rowval[p]
        a = em.AT.nzval[p]
        iszero(a) && continue
        tmin = a > 0 ? (isfinite(L[j]) ? a * L[j] : NEG_INF) : (isfinite(U[j]) ? a * U[j] : NEG_INF)
        tmax = a > 0 ? (isfinite(U[j]) ? a * U[j] : POS_INF) : (isfinite(L[j]) ? a * L[j] : POS_INF)
        if isfinite(tmin)
          sum_min += tmin
        else
          n_min_inf += 1
          only_min_p = p
        end
        if isfinite(tmax)
          sum_max += tmax
        else
          n_max_inf += 1
          only_max_p = p
        end
      end

      if isfinite(ur) && n_min_inf <= 1
        for p in rng
          (n_min_inf == 1 && p != only_min_p) && continue
          j = em.AT.rowval[p]
          a = em.AT.nzval[p]
          iszero(a) && continue
          rest_min = if n_min_inf == 1
            sum_min
          else
            tmin_p = a > 0 ? a * L[j] : a * U[j]
            sum_min - tmin_p
          end
          bnd = (ur - rest_min) / a
          if a > 0
            cand = _cap_denom_up(bnd)
            if tighten_integers && em.is_integer[j]
              cand = floor(BigInt, cand) // BigInt(1)
            end
            if cand < U[j]
              U[j] = cand
              changed = true
            end
          else
            cand = _cap_denom_down(bnd)
            if tighten_integers && em.is_integer[j]
              cand = ceil(BigInt, cand) // BigInt(1)
            end
            if cand > L[j]
              L[j] = cand
              changed = true
            end
          end
        end
      end

      if isfinite(lr) && n_max_inf <= 1
        for p in rng
          (n_max_inf == 1 && p != only_max_p) && continue
          j = em.AT.rowval[p]
          a = em.AT.nzval[p]
          iszero(a) && continue
          rest_max = if n_max_inf == 1
            sum_max
          else
            tmax_p = a > 0 ? a * U[j] : a * L[j]
            sum_max - tmax_p
          end
          bnd = (lr - rest_max) / a
          if a > 0
            cand = _cap_denom_down(bnd)
            if tighten_integers && em.is_integer[j]
              cand = ceil(BigInt, cand) // BigInt(1)
            end
            if cand > L[j]
              L[j] = cand
              changed = true
            end
          else
            cand = _cap_denom_up(bnd)
            if tighten_integers && em.is_integer[j]
              cand = floor(BigInt, cand) // BigInt(1)
            end
            if cand < U[j]
              U[j] = cand
              changed = true
            end
          end
        end
      end
    end
    !changed && break
  end
  return (L, U)
end

"""
    safe_objective_bound(
      em::ExactModel,
      u_mults::AbstractVector;
      extra_A = nothing,
      extra_lcon = ExactRational[],
      extra_ucon = ExactRational[],
      lvar_cert::AbstractVector{ExactRational} = em.lvar,
      uvar_cert::AbstractVector{ExactRational} = em.uvar,
      mode::Symbol = :exact,
    ) -> SafeBoundReport

Certify a valid dual bound on `em` from approximate LP dual multipliers `u_mults` (indexed over
`em.lin_rows`, optionally followed by `extra_A` rows of already-certified valid inequalities)
using Neumaier & Shcherbina (2004), Section 3 (Eqs. (7)–(11)).

Sign convention (matching MOI/JuMP minimization): `u_i >= 0` multiplies `lcon_i`, `u_i <= 0`
multiplies `ucon_i`, with `A' * u ≈ c_min` (`c_min = c` for `:min`, `-c` for `:max`).
"""
function safe_objective_bound(
  em::ExactModel,
  u_mults::AbstractVector;
  extra_A::Union{Nothing, AbstractMatrix} = nothing,
  extra_lcon::AbstractVector = ExactRational[],
  extra_ucon::AbstractVector = ExactRational[],
  lvar_cert::AbstractVector{ExactRational} = em.lvar,
  uvar_cert::AbstractVector{ExactRational} = em.uvar,
  mode::Symbol = :exact,
)
  n = length(em.c)
  m_lin = length(em.lin_rows)
  m_ext = extra_A === nothing ? 0 : size(extra_A, 1)
  length(u_mults) == m_lin + m_ext ||
    throw(DimensionMismatch("Expected $(m_lin + m_ext) dual multipliers, got $(length(u_mults))"))

  A_rel = if m_ext == 0
    em.A[em.lin_rows, :]
  else
    A_ext_rat = SparseMatrixCSC{ExactRational, Int}(
      [_to_exact_rational(extra_A[i, j]) for i = 1:m_ext, j = 1:n] |> sparse,
    )
    vcat(em.A[em.lin_rows, :], A_ext_rat)
  end
  l_rel = vcat(em.lcon[em.lin_rows], ExactRational[_to_exact_rational(v) for v in extra_lcon])
  u_rel = vcat(em.ucon[em.lin_rows], ExactRational[_to_exact_rational(v) for v in extra_ucon])

  m_tot = m_lin + m_ext
  u_rat = Vector{ExactRational}(undef, m_tot)
  for i = 1:m_tot
    ui = _to_exact_rational(u_mults[i])
    # Zero out multipliers attached to missing (+/-Inf) constraint bounds (Neumaier-Shcherbina Eq. (7))
    if ui > zero(ExactRational) && !isfinite(l_rel[i])
      ui = zero(ExactRational)
    elseif ui < zero(ExactRational) && !isfinite(u_rel[i])
      ui = zero(ExactRational)
    end
    u_rat[i] = ui
  end

  c_min = em.objsense == :max ? -em.c : em.c
  d_res = c_min - transpose(A_rel) * u_rat
  max_res = isempty(d_res) ? zero(ExactRational) : maximum(abs, d_res)

  b_term = zero(ExactRational)
  for i = 1:m_tot
    ui = u_rat[i]
    if ui > zero(ExactRational)
      b_term += ui * l_rel[i]
    elseif ui < zero(ExactRational)
      b_term += ui * u_rel[i]
    end
  end

  r_term = zero(ExactRational)
  for j = 1:n
    dj = d_res[j]
    iszero(dj) && continue
    if dj > zero(ExactRational)
      if !isfinite(lvar_cert[j])
        bad_bnd = em.objsense == :max ? POS_INF : NEG_INF
        return SafeBoundReport(
          false,
          bad_bnd,
          Float64(bad_bnd),
          interval(-Inf, Inf),
          max_res,
          em.varnames[j],
          mode,
        )
      end
      r_term += dj * lvar_cert[j]
    else
      if !isfinite(uvar_cert[j])
        bad_bnd = em.objsense == :max ? POS_INF : NEG_INF
        return SafeBoundReport(
          false,
          bad_bnd,
          Float64(bad_bnd),
          interval(-Inf, Inf),
          max_res,
          em.varnames[j],
          mode,
        )
      end
      r_term += dj * uvar_cert[j]
    end
  end

  min_lb_exact = b_term + r_term
  bnd_exact = em.objsense == :max ? (em.c0 - min_lb_exact) : (em.c0 + min_lb_exact)

  # Outward-rounded IntervalArithmetic enclosure (Eq. (9)-(10))
  iv_b = _rat_to_interval(em.c0)
  iv_accum = interval(0.0)
  for i = 1:m_tot
    ui = u_rat[i]
    iszero(ui) && continue
    iv_u = _rat_to_interval(ui)
    iv_rhs = ui > 0 ? _rat_to_interval(l_rel[i]) : _rat_to_interval(u_rel[i])
    iv_accum += iv_u * iv_rhs
  end
  for j = 1:n
    dj = d_res[j]
    iszero(dj) && continue
    iv_d = _rat_to_interval(dj)
    iv_x = dj > 0 ? _rat_to_interval(lvar_cert[j]) : _rat_to_interval(uvar_cert[j])
    iv_accum += iv_d * iv_x
  end
  iv_total = em.objsense == :max ? (iv_b - iv_accum) : (iv_b + iv_accum)
  safe_f64 = em.objsense == :max ? sup(iv_total) : inf(iv_total)
  report_f64 = mode == :interval ? safe_f64 : Float64(bnd_exact)

  return SafeBoundReport(true, bnd_exact, report_f64, iv_total, max_res, "", mode)
end

"""
    compute_safe_lp_bound(
      em::ExactModel;
      lp_optimizer = HiGHS.Optimizer,
      lp_scalar_type::Type{T} = Float64,
      rationalize_dual_basis::Bool = true,
      max_dual_core_dim::Int = 250,
      mode::Symbol = :exact,
    ) where {T <: Real} -> SafeBoundReport

Solve the unconditional LP relaxation of `em` with `lp_optimizer` over `GenericModel{T}` (defaulting
to `HiGHS.Optimizer` in `Float64`, or pure-Julia multi-precision solvers such as
`Tulip.Optimizer{BigFloat}` with `lp_scalar_type = BigFloat`) and postprocess the dual multipliers
on the raw model via `safe_objective_bound`.
"""
function compute_safe_lp_bound(
  em::ExactModel;
  lp_optimizer = HiGHS.Optimizer,
  lp_scalar_type::Type{T} = Float64,
  rationalize_dual_basis::Bool = true,
  max_dual_core_dim::Int = 250,
  mode::Symbol = :exact,
) where {T <: Real}
  n = length(em.c)
  m_lin = length(em.lin_rows)
  c_min = em.objsense == :max ? -em.c : em.c

  lp = GenericModel{T}(lp_optimizer)
  set_silent(lp)
  x = Vector{GenericVariableRef{T}}(undef, n)
  for j = 1:n
    v = @variable(lp)
    isfinite(em.lvar[j]) && set_lower_bound(v, T(em.lvar[j]))
    isfinite(em.uvar[j]) && set_upper_bound(v, T(em.uvar[j]))
    x[j] = v
  end

  con_refs = Vector{ConstraintRef}(undef, m_lin)
  for (k, r) in enumerate(em.lin_rows)
    expr = GenericAffExpr{T, GenericVariableRef{T}}(zero(T))
    for p in nzrange(em.AT, r)
      j = em.AT.rowval[p]
      add_to_expression!(expr, T(em.AT.nzval[p]), x[j])
    end
    lo = em.lcon[r]
    hi = em.ucon[r]
    if lo == hi
      con_refs[k] = @constraint(lp, expr == T(lo))
    elseif isfinite(lo) && isfinite(hi)
      con_refs[k] = @constraint(lp, T(lo) <= expr <= T(hi))
    elseif isfinite(lo)
      con_refs[k] = @constraint(lp, expr >= T(lo))
    else
      con_refs[k] = @constraint(lp, expr <= T(hi))
    end
  end

  obj_e = GenericAffExpr{T, GenericVariableRef{T}}(zero(T))
  for j = 1:n
    !iszero(c_min[j]) && add_to_expression!(obj_e, T(c_min[j]), x[j])
  end
  @objective(lp, Min, obj_e)
  optimize!(lp)

  term = termination_status(lp)
  if term != MOI.OPTIMAL && term != MOI.LOCALLY_SOLVED
    bad = em.objsense == :max ? POS_INF : NEG_INF
    return SafeBoundReport(false, bad, Float64(bad), interval(-Inf, Inf), POS_INF, "LP_$term", mode)
  end

  u_approx = ExactRational[_to_exact_rational(dual(con_refs[k])) for k = 1:m_lin]
  has_inf_var = any(j -> !isfinite(em.lvar[j]) || !isfinite(em.uvar[j]), 1:n)
  l_cert, u_cert = has_inf_var ? propagate_exact_bounds(em) : (em.lvar, em.uvar)
  rep = safe_objective_bound(em, u_approx; lvar_cert = l_cert, uvar_cert = u_cert, mode = mode)

  if rationalize_dual_basis
    try
      b_vars = Int[]
      nb_cons = Int[]
      for j = 1:n
        MOI.get(lp, MOI.VariableBasisStatus(), x[j]) == MOI.BASIC && push!(b_vars, j)
      end
      for k = 1:m_lin
        MOI.get(lp, MOI.ConstraintBasisStatus(), con_refs[k]) != MOI.BASIC && push!(nb_cons, k)
      end
      if length(b_vars) == length(nb_cons) && !isempty(b_vars)
        A_lin = em.A[em.lin_rows, :]
        BT = sparse(transpose(A_lin[nb_cons, b_vars]))
        u_B = solve_exact_linear_system(BT, c_min[b_vars]; max_core_dim = max_dual_core_dim)
        u_exact = zeros(ExactRational, m_lin)
        for (idx, k) in enumerate(nb_cons)
          r = em.lin_rows[k]
          uk = u_B[idx]
          if uk > 0 && !isfinite(em.lcon[r])
            uk = zero(ExactRational)
          elseif uk < 0 && !isfinite(em.ucon[r])
            uk = zero(ExactRational)
          end
          u_exact[k] = uk
        end
        rep_exact =
          safe_objective_bound(em, u_exact; lvar_cert = l_cert, uvar_cert = u_cert, mode = mode)
        if rep_exact.is_valid
          if !rep.is_valid
            return rep_exact
          end
          better =
            em.objsense == :max ? (rep_exact.bound_exact <= rep.bound_exact) :
            (rep_exact.bound_exact >= rep.bound_exact)
          better && return rep_exact
        end
      end
    catch
      # Keep valid Neumaier-Shcherbina bound from approximate multipliers
    end
  end

  return rep
end

"""
    InfeasibilityCertReport

Result of Neumaier & Shcherbina (2004), Section 4 certificate of infeasibility (`d(u) > 0`),
including the borderline valid inequality `r' * x >= rhs_cut` (Eq. (15)).
"""
struct InfeasibilityCertReport
  is_certified_infeasible::Bool
  farkas_margin::ExactRational
  farkas_margin_interval::Interval{Float64}
  borderline_cut_coeffs::Vector{ExactRational}
  borderline_cut_ge_rhs::ExactRational
end

"""
    safe_infeasibility_certificate(
      em::ExactModel,
      u_ray::AbstractVector;
      obj_cutoff::Union{Nothing, Real} = nothing,
    ) -> InfeasibilityCertReport

Certify via Neumaier & Shcherbina (2004), Section 4 (Eqs. (12)–(15)) that the unconditional
linear system of `em` (optionally augmented with an objective-branching cutoff `c0 + c'x <= obj_cutoff`
for `:min` or `>= obj_cutoff` for `:max`) has no feasible solution over `[lvar, uvar]`.
Infeasibility is mathematically guaranteed whenever `farkas_margin > 0 // 1`.
"""
function safe_infeasibility_certificate(
  em::ExactModel,
  u_ray::AbstractVector;
  obj_cutoff::Union{Nothing, Real} = nothing,
)
  n = length(em.c)
  m_lin = length(em.lin_rows)
  has_cut = obj_cutoff !== nothing
  m_tot = m_lin + (has_cut ? 1 : 0)
  length(u_ray) == m_tot ||
    throw(DimensionMismatch("Expected $m_tot Farkas multipliers, got $(length(u_ray))"))

  A_rel = has_cut ? vcat(em.A[em.lin_rows, :], sparse(reshape(em.c, 1, n))) : em.A[em.lin_rows, :]
  l_rel = copy(em.lcon[em.lin_rows])
  u_rel = copy(em.ucon[em.lin_rows])
  if has_cut
    cut_q = _to_exact_rational(obj_cutoff) - em.c0
    if em.objsense == :max
      push!(l_rel, cut_q)
      push!(u_rel, POS_INF)
    else
      push!(l_rel, NEG_INF)
      push!(u_rel, cut_q)
    end
  end

  u_rat = Vector{ExactRational}(undef, m_tot)
  for i = 1:m_tot
    ui = _to_exact_rational(u_ray[i])
    if ui > 0 && !isfinite(l_rel[i])
      ui = zero(ExactRational)
    elseif ui < 0 && !isfinite(u_rel[i])
      ui = zero(ExactRational)
    end
    u_rat[i] = ui
  end

  r = transpose(A_rel) * u_rat
  # Lower bound on u' * A * x:
  lhs_lb = zero(ExactRational)
  iv_margin = interval(0.0)
  for i = 1:m_tot
    ui = u_rat[i]
    iszero(ui) && continue
    if ui > 0
      lhs_lb += ui * l_rel[i]
      iv_margin += _rat_to_interval(ui) * _rat_to_interval(l_rel[i])
    else
      lhs_lb += ui * u_rel[i]
      iv_margin += _rat_to_interval(ui) * _rat_to_interval(u_rel[i])
    end
  end

  # Upper bound on r' * x over [lvar, uvar]:
  rx_ub = zero(ExactRational)
  unbounded_hit = false
  for j = 1:n
    rj = r[j]
    iszero(rj) && continue
    if rj > 0
      if !isfinite(em.uvar[j])
        unbounded_hit = true
        break
      end
      rx_ub += rj * em.uvar[j]
      iv_margin -= _rat_to_interval(rj) * _rat_to_interval(em.uvar[j])
    else
      if !isfinite(em.lvar[j])
        unbounded_hit = true
        break
      end
      rx_ub += rj * em.lvar[j]
      iv_margin -= _rat_to_interval(rj) * _rat_to_interval(em.lvar[j])
    end
  end

  if unbounded_hit
    return InfeasibilityCertReport(false, NEG_INF, interval(-Inf), r, lhs_lb)
  end

  d_margin = lhs_lb - rx_ub
  return InfeasibilityCertReport(d_margin > zero(ExactRational), d_margin, iv_margin, r, lhs_lb)
end

"""
    certify_lp_infeasibility(em::ExactModel; obj_cutoff = nothing, lp_optimizer = HiGHS.Optimizer) -> InfeasibilityCertReport

Construct an optimal Farkas multiplier vector `u in [-1, 1]^m` via an auxiliary dual LP in
`lp_optimizer` and verify `d(u) > 0 // 1` in exact arithmetic over `ℚ`.
"""
function certify_lp_infeasibility(
  em::ExactModel;
  obj_cutoff::Union{Nothing, Real} = nothing,
  lp_optimizer = HiGHS.Optimizer,
)
  n = length(em.c)
  m_lin = length(em.lin_rows)
  has_cut = obj_cutoff !== nothing
  A_rel = has_cut ? vcat(em.A[em.lin_rows, :], sparse(reshape(em.c, 1, n))) : em.A[em.lin_rows, :]
  l_rel = copy(em.lcon[em.lin_rows])
  u_rel = copy(em.ucon[em.lin_rows])
  if has_cut
    cut_q = _to_exact_rational(obj_cutoff) - em.c0
    if em.objsense == :max
      push!(l_rel, cut_q)
      push!(u_rel, POS_INF)
    else
      push!(l_rel, NEG_INF)
      push!(u_rel, cut_q)
    end
  end

  m_tot = length(l_rel)
  farkas_lp = Model(lp_optimizer)
  set_silent(farkas_lp)

  @variable(farkas_lp, 0.0 <= u_pos[i = 1:m_tot] <= (isfinite(l_rel[i]) ? 1.0 : 0.0))
  @variable(farkas_lp, 0.0 <= u_neg[i = 1:m_tot] <= (isfinite(u_rel[i]) ? 1.0 : 0.0))
  @variable(farkas_lp, r_pos[j = 1:n] >= 0.0)
  @variable(farkas_lp, r_neg[j = 1:n] >= 0.0)

  for j = 1:n
    !isfinite(em.uvar[j]) && fix(r_pos[j], 0.0; force = true)
    !isfinite(em.lvar[j]) && fix(r_neg[j], 0.0; force = true)
    expr_j = AffExpr(0.0)
    for p in nzrange(A_rel, j)
      i = A_rel.rowval[p]
      aij = Float64(A_rel.nzval[p])
      add_to_expression!(expr_j, aij, u_pos[i])
      add_to_expression!(expr_j, -aij, u_neg[i])
    end
    @constraint(farkas_lp, expr_j == r_pos[j] - r_neg[j])
  end

  margin_expr = AffExpr(0.0)
  for i = 1:m_tot
    isfinite(l_rel[i]) && add_to_expression!(margin_expr, Float64(l_rel[i]), u_pos[i])
    isfinite(u_rel[i]) && add_to_expression!(margin_expr, -Float64(u_rel[i]), u_neg[i])
  end
  for j = 1:n
    isfinite(em.uvar[j]) && add_to_expression!(margin_expr, -Float64(em.uvar[j]), r_pos[j])
    isfinite(em.lvar[j]) && add_to_expression!(margin_expr, Float64(em.lvar[j]), r_neg[j])
  end
  @objective(farkas_lp, Max, margin_expr)
  optimize!(farkas_lp)

  u_vec = ExactRational[
    _to_exact_rational(value(u_pos[i])) - _to_exact_rational(value(u_neg[i])) for i = 1:m_tot
  ]
  return safe_infeasibility_certificate(em, u_vec; obj_cutoff = obj_cutoff)
end

"""
    mir_rounding_lemma(a::AbstractVector, alpha::Real, s::Real = 1 // 1) -> (b::Vector{ExactRational}, beta::ExactRational)

Exact rational implementation of Neumaier & Shcherbina (2004), Lemma 6.1 (Eq. (16), p. 291):
Given `s > 0`, `a in ℚ^n`, `alpha in ℚ`, returns `(b, beta)` certifying that for every
non-negative integer vector `0 <= z in ℤ^n`:

    |a' * z - alpha| >= b' * z + beta.
"""
function mir_rounding_lemma(a_in::AbstractVector, alpha_in::Real, s_in::Real = 1 // 1)
  s = _to_exact_rational(s_in)
  s > zero(ExactRational) || throw(ArgumentError("Scale s must be > 0, got $s"))
  alpha = _to_exact_rational(alpha_in)
  a = ExactRational[_to_exact_rational(v) for v in a_in]

  ratio_alpha = alpha / s
  q = ratio_alpha - (floor(BigInt, ratio_alpha) // BigInt(1))
  beta = (2 * q - 1) * alpha + 2 * s * q * (1 - q)

  b = Vector{ExactRational}(undef, length(a))
  for k in eachindex(a)
    rk = a[k] / s
    a_lo = s * (floor(BigInt, rk) // BigInt(1))
    a_hi = s * (ceil(BigInt, rk) // BigInt(1))
    b[k] = abs(a[k] - a_lo - q * (a_hi - a_lo)) + a_lo - q * (a_hi + a_lo)
  end
  return (b, beta)
end

"""
    safe_aggregate_row(em::ExactModel, w::AbstractVector; a_approx = nothing) -> (a::Vector{ExactRational}, rhs_ub::ExactRational)

Neumaier & Shcherbina (2004), Section 7 (Eqs. (18)–(20), pp. 292–293):
Aggregate `em.lin_rows` with weight vector `w` (`w_i > 0` selects `ucon`, `w_i < 0` selects `lcon`),
compensating for any residual `r = A_lin' * w - a_approx` so `a' * x <= rhs_ub` is rigorously valid.
"""
function safe_aggregate_row(
  em::ExactModel,
  w_in::AbstractVector;
  a_approx::Union{Nothing, AbstractVector} = nothing,
)
  m_lin = length(em.lin_rows)
  n = length(em.c)
  length(w_in) == m_lin ||
    throw(DimensionMismatch("Weight vector length $(length(w_in)) != m_lin $m_lin"))

  w = Vector{ExactRational}(undef, m_lin)
  for k = 1:m_lin
    r = em.lin_rows[k]
    wk = _to_exact_rational(w_in[k])
    if wk > 0 && !isfinite(em.ucon[r])
      wk = zero(ExactRational)
    elseif wk < 0 && !isfinite(em.lcon[r])
      wk = zero(ExactRational)
    end
    w[k] = wk
  end

  A_lin = em.A[em.lin_rows, :]
  a_exact = transpose(A_lin) * w
  a = a_approx === nothing ? a_exact : ExactRational[_to_exact_rational(v) for v in a_approx]
  length(a) == n || throw(DimensionMismatch("a_approx length $(length(a)) != $n"))

  # Residual r = A' * w - a, so a' * x = w' * A * x - r' * x <= sup(w'b) - inf(r'x)
  r_res = a_exact - a
  gamma = zero(ExactRational)
  for k = 1:m_lin
    wk = w[k]
    r = em.lin_rows[k]
    if wk > 0
      gamma += wk * em.ucon[r]
    elseif wk < 0
      gamma += wk * em.lcon[r]
    end
  end
  for j = 1:n
    rj = r_res[j]
    iszero(rj) && continue
    if rj > 0
      !isfinite(em.lvar[j]) &&
        throw(ArgumentError("Unbounded lvar on nonzero residual $(em.varnames[j])"))
      gamma -= rj * em.lvar[j]
    else
      !isfinite(em.uvar[j]) &&
        throw(ArgumentError("Unbounded uvar on nonzero residual $(em.varnames[j])"))
      gamma -= rj * em.uvar[j]
    end
  end

  return (a, gamma)
end

"""
    MIRCut

Certified Mixed-Integer Rounding inequality `e' * x <= d' * z + delta` valid for all continuous `x`
and non-negative integer `0 <= z in ℤ^n` satisfying `e' * x <= a1' * z + eps1` and `e' * x <= a2' * z + eps2`.
"""
struct MIRCut
  e::Vector{ExactRational}
  d::Vector{ExactRational}
  delta::ExactRational
  scale_s::ExactRational
end

"""
    safe_mir_pair_cut(e, a1, eps1, a2, eps2; s = nothing, z_star = nothing) -> MIRCut

Neumaier & Shcherbina (2004), Section 7 (Eqs. (21)–(23), p. 293):
Combine two valid mixed-integer inequalities `e' * x <= a1' * z + eps1` and `e' * x <= a2' * z + eps2`
(`0 <= z in ℤ^n`) via Lemma 6.1 into the certified MIR cut `e' * x <= d' * z + delta`.
If `s === nothing` and `z_star !== nothing`, automatically selects `s > 0` from the natural trial
discontinuity set in Eq. (23) maximizing `Δ(s) = b' * z_star + beta - |a' * z_star - alpha|`.
"""
function safe_mir_pair_cut(
  e_in::AbstractVector,
  a1_in::AbstractVector,
  eps1_in::Real,
  a2_in::AbstractVector,
  eps2_in::Real;
  s::Union{Nothing, Real} = nothing,
  z_star::Union{Nothing, AbstractVector} = nothing,
)
  e = ExactRational[_to_exact_rational(v) for v in e_in]
  a1 = ExactRational[_to_exact_rational(v) for v in a1_in]
  a2 = ExactRational[_to_exact_rational(v) for v in a2_in]
  length(a1) == length(a2) || throw(DimensionMismatch("a1 and a2 lengths must match"))
  eps1 = _to_exact_rational(eps1_in)
  eps2 = _to_exact_rational(eps2_in)
  a_diff = a1 .- a2
  alpha = eps2 - eps1

  s_rat = if s !== nothing
    _to_exact_rational(s)
  elseif z_star !== nothing
    zs = ExactRational[_to_exact_rational(v) for v in z_star]
    candidates = ExactRational[one(ExactRational)]
    for j in eachindex(a_diff)
      aj = abs(a_diff[j])
      if !iszero(aj) && denominator(zs[j]) != 1
        for m = 1:4
          push!(candidates, aj / ExactRational(m))
        end
      end
    end
    if !iszero(alpha)
      for m = 1:4
        push!(candidates, abs(alpha) / ExactRational(2 * m - 1))
      end
    end
    best_s = one(ExactRational)
    best_delta = NEG_INF
    base_abs = abs(dot(a_diff, zs) - alpha)
    for sc in unique(candidates)
      sc > zero(ExactRational) || continue
      bc, betac = mir_rounding_lemma(a_diff, alpha, sc)
      dc = dot(bc, zs) + betac - base_abs
      if dc > best_delta
        best_delta = dc
        best_s = sc
      end
    end
    best_s
  else
    one(ExactRational)
  end

  b, beta = mir_rounding_lemma(a_diff, alpha, s_rat)
  half = BigInt(1) // BigInt(2)
  d = half .* (a1 .+ a2 .- b)
  delta = half * (eps1 + eps2 - beta)
  return MIRCut(e, d, delta, s_rat)
end

"""
    GeneralizedGomoryCut

Certified Section 8 Generalized Gomory Cut (Neumaier & Shcherbina 2004, Eq. (28), p. 295):
`cut_x' * x + cut_z' * z <= cut_rhs`, equivalent to `b' * z + beta <= |y|' * (A_act * x + B_act * z - d_act) + Delta`.
"""
struct GeneralizedGomoryCut
  cut_x::Vector{ExactRational}
  cut_z::Vector{ExactRational}
  cut_rhs::ExactRational
  b::Vector{ExactRational}
  beta::ExactRational
  Delta::ExactRational
end

"""
    safe_generalized_gomory_cut(
      A_act, B_act, d_act, y_approx, a_int;
      x_lo = ExactRational[], x_hi = ExactRational[],
      z_lo = ExactRational[], z_hi = ExactRational[],
      alpha_approx = nothing,
    ) -> GeneralizedGomoryCut

Certify a traditional or Ceria–Cornuéjols–Dawande generalized Gomory cut from active inequalities
`A_act * x + B_act * z >= d_act` (`0 <= z in ℤ^nz`) and approximate multipliers `y_approx` via
Neumaier & Shcherbina (2004), Section 8 (Eqs. (24)–(28), pp. 294–295).
When `y_approx` is exact (`A_act' * y == 0`, `B_act' * y == a_int`), `Delta == 0 // 1` identically.
"""
function safe_generalized_gomory_cut(
  A_act_in::AbstractMatrix,
  B_act_in::AbstractMatrix,
  d_act_in::AbstractVector,
  y_in::AbstractVector,
  a_in::AbstractVector;
  x_lo::AbstractVector = ExactRational[],
  x_hi::AbstractVector = ExactRational[],
  z_lo::AbstractVector = ExactRational[],
  z_hi::AbstractVector = ExactRational[],
  alpha_approx::Union{Nothing, Real} = nothing,
)
  m_act, nx = size(A_act_in)
  size(B_act_in, 1) == m_act || throw(DimensionMismatch("A_act and B_act row counts must match"))
  nz = size(B_act_in, 2)

  A_act = ExactRational[_to_exact_rational(A_act_in[i, j]) for i = 1:m_act, j = 1:nx]
  B_act = ExactRational[_to_exact_rational(B_act_in[i, j]) for i = 1:m_act, j = 1:nz]
  d_act = ExactRational[_to_exact_rational(v) for v in d_act_in]
  y = ExactRational[_to_exact_rational(v) for v in y_in]
  a = ExactRational[_to_exact_rational(v) for v in a_in]

  alpha = alpha_approx === nothing ? dot(y, d_act) : _to_exact_rational(alpha_approx)
  b, beta = mir_rounding_lemma(a, alpha, 1 // 1)

  q_res = nx > 0 ? (transpose(A_act) * y) : ExactRational[]
  r_res = transpose(B_act) * y .- a
  delta_res = alpha - dot(y, d_act)

  # Rigorous upper bound Delta >= sup |q_res' * x + r_res' * z + delta_res|
  sup_err = delta_res
  inf_err = delta_res
  for j = 1:nx
    qj = q_res[j]
    iszero(qj) && continue
    (
      isempty(x_lo) ||
      !isfinite(_to_exact_rational(x_lo[j])) ||
      !isfinite(_to_exact_rational(x_hi[j]))
    ) && throw(ArgumentError("Finite x bounds required when q_res[$j] != 0"))
    xlo_j, xhi_j = _to_exact_rational(x_lo[j]), _to_exact_rational(x_hi[j])
    sup_err += qj > 0 ? qj * xhi_j : qj * xlo_j
    inf_err += qj > 0 ? qj * xlo_j : qj * xhi_j
  end
  for k = 1:nz
    rk = r_res[k]
    iszero(rk) && continue
    zlo_k = isempty(z_lo) ? zero(ExactRational) : _to_exact_rational(z_lo[k])
    (isempty(z_hi) || !isfinite(_to_exact_rational(z_hi[k]))) &&
      throw(ArgumentError("Finite z upper bounds required when r_res[$k] != 0"))
    zhi_k = _to_exact_rational(z_hi[k])
    sup_err += rk > 0 ? rk * zhi_k : rk * zlo_k
    inf_err += rk > 0 ? rk * zlo_k : rk * zhi_k
  end
  Delta = max(abs(sup_err), abs(inf_err))

  abs_y = abs.(y)
  # b' * z + beta <= |y|' * (A_act * x + B_act * z - d_act) + Delta
  # <=> (-|y|' * A_act) * x + (b' - |y|' * B_act) * z <= Delta - beta - |y|' * d_act
  cut_x = nx > 0 ? -(transpose(A_act) * abs_y) : ExactRational[]
  cut_z = b .- (transpose(B_act) * abs_y)
  cut_rhs = Delta - beta - dot(abs_y, d_act)

  return GeneralizedGomoryCut(cut_x, cut_z, cut_rhs, b, beta, Delta)
end

"""
    certify_optimality(primal_rep::PrimalAuditReport, dual_rep::SafeBoundReport; sense::Symbol = :min, rel_tol::ExactRational = 1 // 1_000_000)

Compare a certified primal report and certified dual bound in exact arithmetic over `ℚ`, returning
`(is_exact_optimal, is_tol_optimal, rel_gap_exact)`.
"""
function certify_optimality(
  primal_rep::PrimalAuditReport,
  dual_rep::SafeBoundReport;
  sense::Symbol = :min,
  rel_tol::ExactRational = BigInt(1) // BigInt(1_000_000),
)
  if !primal_rep.is_exact_feasible || !dual_rep.is_valid
    return (false, false, POS_INF)
  end
  P = primal_rep.obj_exact
  D = dual_rep.bound_exact
  raw_gap = sense == :max ? (D - P) : (P - D)
  # If raw_gap < 0 in exact arithmetic, dual bound contradicts primal feasibility!
  raw_gap < zero(ExactRational) && return (false, false, raw_gap)
  denom = max(one(ExactRational), abs(P), abs(D))
  rel_gap = raw_gap / denom
  return (iszero(raw_gap), rel_gap <= rel_tol, rel_gap)
end
