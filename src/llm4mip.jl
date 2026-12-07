# LLM4MIP Campaign Auditor, Table 6 Anomaly Detector, and Exact Instance Anonymizer.

"""
    InstanceCampaignAudit

End-to-end exact rational audit record for an `LLM4MIP` benchmark instance, suitable for JSON
serialization into `data/exact-audit-217.json` and flagging Table 6 baseline/incumbent anomalies.
"""
struct InstanceCampaignAudit
  instance::String
  mps_sha256::String
  objsense::Symbol
  nvar::Int
  ncon::Int
  n_indicators::Int
  safe_root_lp_bound::ExactRational
  safe_root_lp_float::Float64
  miplib_sol_exact_feasible::Union{Nothing, Bool}
  miplib_sol_tol_feasible::Union{Nothing, Bool}
  miplib_sol_max_viol::Union{Nothing, ExactRational}
  miplib_sol_obj_exact::Union{Nothing, ExactRational}
  llm4mip_sol_exact_feasible::Union{Nothing, Bool}
  llm4mip_rationalized_feasible::Union{Nothing, Bool}
  llm4mip_obj_exact::Union{Nothing, ExactRational}
  copt_baseline_dual_contradicts_primal::Union{Nothing, Bool}
  anomaly_flags::Vector{String}
end

"""
    audit_campaign_instance(
      em::ExactModel;
      miplib_sol = nothing,
      llm4mip_sol = nothing,
      copt_baseline_dual::Union{Nothing, Real} = nothing,
      lp_optimizer = HiGHS.Optimizer,
      compute_root_lp::Bool = true,
    ) -> InstanceCampaignAudit

Run a comprehensive exact rational audit on `em`, rationalizing candidate incumbents, computing a
certified Neumaier–Shcherbina root LP bound, and detecting corrupted MIPLIB v36 incumbents or
spurious floating-point solver dual baselines (such as Table 6 anomalies in `LLM4MIP`).
"""
function audit_campaign_instance(
  em::ExactModel;
  miplib_sol = nothing,
  llm4mip_sol = nothing,
  copt_baseline_dual::Union{Nothing, Real} = nothing,
  lp_optimizer = HiGHS.Optimizer,
  compute_root_lp::Bool = true,
)
  flags = String[]

  root_rep = if compute_root_lp
    compute_safe_lp_bound(em; lp_optimizer = lp_optimizer)
  else
    b = em.objsense == :max ? POS_INF : NEG_INF
    SafeBoundReport(false, b, Float64(b), interval(-Inf, Inf), zero(ExactRational), "", :exact)
  end

  best_certified_primal = nothing

  mip_ex_feas = nothing
  mip_tol_feas = nothing
  mip_viol = nothing
  mip_obj = nothing
  if miplib_sol !== nothing
    rep_m = audit_primal(em, miplib_sol)
    mip_ex_feas = rep_m.is_exact_feasible
    mip_tol_feas = rep_m.is_tol_feasible
    mip_viol = rep_m.max_violation
    mip_obj = rep_m.obj_exact

    if rep_m.is_exact_feasible
      best_certified_primal = rep_m.obj_exact
    else
      rat_m = rationalize_primal(em, miplib_sol; lp_optimizer = lp_optimizer)
      if rat_m.audit.is_exact_feasible
        push!(flags, "MIPLIB_SOL_NEEDS_BASIS_RATIONALIZATION")
        mip_obj = rat_m.audit.obj_exact
        best_certified_primal = rat_m.audit.obj_exact
      elseif rep_m.is_tol_feasible
        push!(flags, "MIPLIB_SOL_ONLY_TOL_FEASIBLE")
      else
        push!(flags, "MIPLIB_V36_INCUMBENT_INFEASIBLE")
      end
    end

    if root_rep.is_valid
      contradicts_lp =
        em.objsense == :max ? (rep_m.obj_exact > root_rep.bound_exact) :
        (rep_m.obj_exact < root_rep.bound_exact)
      contradicts_lp &&
        !("MIPLIB_V36_INCUMBENT_INFEASIBLE" in flags) &&
        push!(flags, "MIPLIB_SOL_VIOLATES_SAFE_ROOT_LP_BOUND")
    end
  end

  llm_ex_feas = nothing
  llm_rat_feas = nothing
  llm_obj = nothing
  if llm4mip_sol !== nothing
    rep_l = audit_primal(em, llm4mip_sol)
    llm_ex_feas = rep_l.is_exact_feasible
    rat_l = rationalize_primal(em, llm4mip_sol; lp_optimizer = lp_optimizer)
    llm_rat_feas = rat_l.audit.is_exact_feasible
    llm_obj = rat_l.audit.is_exact_feasible ? rat_l.audit.obj_exact : rep_l.obj_exact
    if rat_l.audit.is_exact_feasible
      if best_certified_primal === nothing
        best_certified_primal = rat_l.audit.obj_exact
      else
        best_certified_primal =
          em.objsense == :max ? max(best_certified_primal, rat_l.audit.obj_exact) :
          min(best_certified_primal, rat_l.audit.obj_exact)
      end
    else
      push!(flags, "LLM4MIP_SOL_FAILED_EXACT_RATIONALIZATION")
    end
  end

  copt_contradicts = nothing
  if copt_baseline_dual !== nothing && best_certified_primal !== nothing
    copt_q = _to_exact_rational(copt_baseline_dual)
    copt_contradicts =
      em.objsense == :max ? (copt_q < best_certified_primal) : (copt_q > best_certified_primal)
    copt_contradicts && push!(flags, "SPURIOUS_FLOATING_POINT_BASELINE_DUAL")
  end

  return InstanceCampaignAudit(
    em.name,
    em.mps_sha256,
    em.objsense,
    length(em.c),
    size(em.A, 1),
    length(em.indicators),
    root_rep.bound_exact,
    root_rep.bound_float,
    mip_ex_feas,
    mip_tol_feas,
    mip_viol,
    mip_obj,
    llm_ex_feas,
    llm_rat_feas,
    llm_obj,
    copt_contradicts,
    flags,
  )
end

function _exact_decimal_or_frac_mps_str(q::ExactRational)
  # If denominator is of the form 2^a * 5^b, emit exact terminating decimal string for universal MPS compatibility!
  den = denominator(q)
  den == 1 && return string(numerator(q))

  d = den
  a = 0
  while iseven(d)
    d >>= 1
    a += 1
  end
  b = 0
  while mod(d, 5) == 0
    d = div(d, 5)
    b += 1
  end

  if d == 1
    k = max(a, b)
    scaled = numerator(q) * (BigInt(2)^(k - a)) * (BigInt(5)^(k - b))
    sgn_str = scaled < 0 ? "-" : ""
    digits_s = string(abs(scaled))
    if length(digits_s) <= k
      padded = lpad(digits_s, k, '0')
      return "$(sgn_str)0.$padded"
    else
      split_pt = length(digits_s) - k
      return "$(sgn_str)$(digits_s[1:split_pt]).$(digits_s[(split_pt + 1):end])"
    end
  end

  # Non-terminating rational: emit 17-digit scientific Float64 fallback for external solvers
  return string(Float64(q))
end

"""
    anonymize_mps_exact(em::ExactModel, out_mps_path::AbstractString; row_perm = nothing, col_perm = nothing) -> NamedTuple

Write a free-format anonymized `.mps` (or `.mps.gz`) file by permuting rows and columns of `em`
and renaming variables to `v1..vn` and constraints to `r1..rm`, preserving exact terminating
decimal coefficients from `ℚ` without `Float64` roundoff, and returning the permutation bijection
needed to map solutions back via `unanonymize_solution`.
"""
function anonymize_mps_exact(
  em::ExactModel,
  out_mps_path::AbstractString;
  row_perm::Union{Nothing, Vector{Int}} = nothing,
  col_perm::Union{Nothing, Vector{Int}} = nothing,
)
  m, n = size(em.A)
  rperm = row_perm === nothing ? collect(m:-1:1) : copy(row_perm)
  cperm = col_perm === nothing ? collect(n:-1:1) : copy(col_perm)
  (sort(rperm) == collect(1:m) && sort(cperm) == collect(1:n)) ||
    throw(ArgumentError("row_perm and col_perm must be valid permutations"))

  inv_rperm = invperm(rperm)
  inv_cperm = invperm(cperm)

  function _emit_mps(io::IO)
    println(io, "NAME          ANONYMIZED")
    println(io, "OBJSENSE")
    println(io, "  ", em.objsense == :max ? "MAX" : "MIN")

    println(io, "ROWS")
    println(io, " N  OBJ")
    for new_i = 1:m
      old_i = rperm[new_i]
      rt = em.contypes[old_i]
      ch = rt == QPSReader.RTYPE_EqualTo ? "E" : (rt == QPSReader.RTYPE_LessThan ? "L" : "G")
      println(io, " $ch  r$new_i")
    end

    println(io, "COLUMNS")
    in_int_block = false
    for new_j = 1:n
      old_j = cperm[new_j]
      vt = em.vartypes[old_j]
      want_int = (vt == QPSReader.VTYPE_Integer || vt == QPSReader.VTYPE_Binary)
      if want_int && !in_int_block
        println(io, "    MARK_INT_S  'MARKER'  'INTORG'")
        in_int_block = true
      elseif !want_int && in_int_block
        println(io, "    MARK_INT_E  'MARKER'  'INTEND'")
        in_int_block = false
      end

      if !iszero(em.c[old_j])
        println(io, "    v$new_j  OBJ  $(_exact_decimal_or_frac_mps_str(em.c[old_j]))")
      end

      entries = Tuple{Int, ExactRational}[]
      for p in nzrange(em.A, old_j)
        old_i = em.A.rowval[p]
        val = em.A.nzval[p]
        !iszero(val) && push!(entries, (inv_rperm[old_i], val))
      end
      sort!(entries; by = first)
      for (new_i, val) in entries
        println(io, "    v$new_j  r$new_i  $(_exact_decimal_or_frac_mps_str(val))")
      end
    end
    in_int_block && println(io, "    MARK_INT_E  'MARKER'  'INTEND'")

    println(io, "RHS")
    !iszero(em.c0) && println(io, "    RHS1  OBJ  $(_exact_decimal_or_frac_mps_str(-em.c0))")
    ranged_list = Tuple{Int, ExactRational}[]
    for new_i = 1:m
      old_i = rperm[new_i]
      rt = em.contypes[old_i]
      lo, hi = em.lcon[old_i], em.ucon[old_i]
      if rt == QPSReader.RTYPE_EqualTo
        !iszero(lo) && println(io, "    RHS1  r$new_i  $(_exact_decimal_or_frac_mps_str(lo))")
      elseif rt == QPSReader.RTYPE_LessThan
        !iszero(hi) && println(io, "    RHS1  r$new_i  $(_exact_decimal_or_frac_mps_str(hi))")
        isfinite(lo) && push!(ranged_list, (new_i, hi - lo))
      elseif rt == QPSReader.RTYPE_GreaterThan
        !iszero(lo) && println(io, "    RHS1  r$new_i  $(_exact_decimal_or_frac_mps_str(lo))")
        isfinite(hi) && push!(ranged_list, (new_i, hi - lo))
      end
    end

    if !isempty(ranged_list)
      println(io, "RANGES")
      for (new_i, rng_v) in ranged_list
        println(io, "    RNG1  r$new_i  $(_exact_decimal_or_frac_mps_str(rng_v))")
      end
    end

    println(io, "BOUNDS")
    for new_j = 1:n
      old_j = cperm[new_j]
      vt = em.vartypes[old_j]
      lo, hi = em.lvar[old_j], em.uvar[old_j]
      if vt == QPSReader.VTYPE_Binary && lo == 0 && hi == 1
        println(io, " BV BND1  v$new_j")
      elseif lo == hi && isfinite(lo)
        println(io, " FX BND1  v$new_j  $(_exact_decimal_or_frac_mps_str(lo))")
      elseif !isfinite(lo) && !isfinite(hi)
        println(io, " FR BND1  v$new_j")
      else
        if !isfinite(lo)
          println(io, " MI BND1  v$new_j")
        else
          bkw = (vt == QPSReader.VTYPE_Integer || vt == QPSReader.VTYPE_Binary) ? "LI" : "LO"
          println(io, " $bkw BND1  v$new_j  $(_exact_decimal_or_frac_mps_str(lo))")
        end
        if isfinite(hi)
          bkw = (vt == QPSReader.VTYPE_Integer || vt == QPSReader.VTYPE_Binary) ? "UI" : "UP"
          println(io, " $bkw BND1  v$new_j  $(_exact_decimal_or_frac_mps_str(hi))")
        else
          println(io, " PL BND1  v$new_j")
        end
      end
    end

    if !isempty(em.indicators)
      println(io, "INDICATORS")
      for ind in em.indicators
        new_r = inv_rperm[ind.row]
        new_v = inv_cperm[ind.binvar]
        println(io, " IF r$new_r  v$new_v  $(ind.active_val)")
      end
    end

    println(io, "ENDATA")
  end

  if endswith(lowercase(out_mps_path), ".gz")
    open(out_mps_path, "w") do raw_io
      stream = GzipCompressorStream(raw_io)
      try
        _emit_mps(stream)
      finally
        close(stream)
      end
    end
  else
    open(_emit_mps, out_mps_path, "w")
  end

  return (mps_path = out_mps_path, row_perm = rperm, col_perm = cperm)
end

"""
    unanonymize_solution(x_anon::AbstractVector, col_perm::AbstractVector{Int}) -> Vector

Map a solution vector `x_anon` from an anonymized instance (`v1..vn`) back to the original
variable ordering of `ExactModel` (`x_orig[col_perm[new_j]] = x_anon[new_j]`).
"""
function unanonymize_solution(x_anon::AbstractVector{T}, col_perm::AbstractVector{Int}) where {T}
  n = length(col_perm)
  length(x_anon) == n || throw(DimensionMismatch("x_anon length $(length(x_anon)) != $n"))
  x_orig = Vector{T}(undef, n)
  for new_j = 1:n
    x_orig[col_perm[new_j]] = x_anon[new_j]
  end
  return x_orig
end
