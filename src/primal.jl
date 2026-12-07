"""
    PrimalAuditReport

Complete exact rational feasibility report over `ℚ` for a candidate primal vector `x`.
`is_exact_feasible` holds iff every integrality, variable bound, linear constraint, and
active indicator constraint has exact violation `0 // 1`.
"""
struct PrimalAuditReport
  is_exact_feasible::Bool
  is_tol_feasible::Bool
  tol::ExactRational
  max_violation::ExactRational
  int_violation::ExactRational
  box_violation::ExactRational
  lin_violation::ExactRational
  ind_violation::ExactRational
  obj_exact::ExactRational
  obj_float::Float64
  worst_int_var::String
  worst_box_var::String
  worst_lin_con::String
  worst_ind_con::String
  active_indicators::Int
end

function Base.show(io::IO, r::PrimalAuditReport)
  status =
    r.is_exact_feasible ? "EXACT_FEASIBLE (0//1)" :
    (r.is_tol_feasible ? "TOL_FEASIBLE (<= $(r.tol))" : "INFEASIBLE")
  print(
    io,
    "PrimalAuditReport($status, obj_float=$(r.obj_float), max_viol=$(Float64(r.max_violation)) ",
    "[int=$(Float64(r.int_violation)), box=$(Float64(r.box_violation)), ",
    "lin=$(Float64(r.lin_violation)), ind=$(Float64(r.ind_violation))])",
  )
end

function _extract_x_vector(em::ExactModel, x_in::Vector{ExactRational})
  length(x_in) == length(em.c) ||
    throw(DimensionMismatch("Expected length $(length(em.c)), got $(length(x_in))"))
  return x_in
end
_extract_x_vector(em::ExactModel, ps::ParsedSolution) = _extract_x_vector(em, ps.x)
_extract_x_vector(em::ExactModel, x_in) = read_solution(em, x_in).x

"""
    audit_primal(em::ExactModel, x_in; tol::Rational{BigInt} = 1 // 1_000_000) -> PrimalAuditReport

Audit a primal candidate `x_in` (vector, `ParsedSolution`, `Dict`, or `.sol`/`.sol.gz` path)
against the raw, unpresolved rational model `em` in exact arithmetic over `ℚ`.
"""
function audit_primal(em::ExactModel, x_in; tol::ExactRational = BigInt(1) // BigInt(1_000_000))
  x = _extract_x_vector(em, x_in)
  n = length(em.c)

  int_viol = zero(ExactRational)
  worst_int = ""
  for j in em.int_vars
    v = abs(x[j] - (round(BigInt, x[j]) // BigInt(1)))
    if v > int_viol
      int_viol = v
      worst_int = em.varnames[j]
    end
  end

  box_viol = zero(ExactRational)
  worst_box = ""
  for j = 1:n
    lo = em.lvar[j]
    hi = em.uvar[j]
    v_lo = isfinite(lo) ? max(zero(ExactRational), lo - x[j]) : zero(ExactRational)
    v_hi = isfinite(hi) ? max(zero(ExactRational), x[j] - hi) : zero(ExactRational)
    v = max(v_lo, v_hi)
    if v > box_viol
      box_viol = v
      worst_box = em.varnames[j]
    end
  end

  Ax = em.A * x

  lin_viol = zero(ExactRational)
  worst_lin = ""
  for i in em.lin_rows
    lo = em.lcon[i]
    hi = em.ucon[i]
    v_lo = isfinite(lo) ? max(zero(ExactRational), lo - Ax[i]) : zero(ExactRational)
    v_hi = isfinite(hi) ? max(zero(ExactRational), Ax[i] - hi) : zero(ExactRational)
    v = max(v_lo, v_hi)
    if v > lin_viol
      lin_viol = v
      worst_lin = em.connames[i]
    end
  end

  ind_viol = zero(ExactRational)
  worst_ind = ""
  n_active_ind = 0
  for ind in em.indicators
    z_snap = round(BigInt, x[ind.binvar])
    if z_snap == ind.active_val
      n_active_ind += 1
      act_val = Ax[ind.row]
      v_lo = isfinite(ind.lhs) ? max(zero(ExactRational), ind.lhs - act_val) : zero(ExactRational)
      v_hi = isfinite(ind.rhs) ? max(zero(ExactRational), act_val - ind.rhs) : zero(ExactRational)
      v = max(v_lo, v_hi)
      if v > ind_viol
        ind_viol = v
        worst_ind = em.connames[ind.row]
      end
    end
  end

  max_viol = max(int_viol, box_viol, lin_viol, ind_viol)
  obj_ex = em.c0 + dot(em.c, x)
  return PrimalAuditReport(
    iszero(max_viol),
    max_viol <= tol,
    tol,
    max_viol,
    int_viol,
    box_viol,
    lin_viol,
    ind_viol,
    obj_ex,
    Float64(obj_ex),
    worst_int,
    worst_box,
    worst_lin,
    worst_ind,
    n_active_ind,
  )
end

"""
    RationalizeReport

Result of `rationalize_primal`, holding the rationalized vector `x_exact`, its exact
`PrimalAuditReport`, status symbol, and the dimension of the rationalized continuous LP basis.
"""
struct RationalizeReport
  x_exact::Vector{ExactRational}
  audit::PrimalAuditReport
  status::Symbol
  basis_dim::Int
end

"""
    rationalize_primal(em::ExactModel, x_approx; lp_optimizer = HiGHS.Optimizer, optimize_continuous::Bool = true) -> RationalizeReport

Project an approximate floating-point solution `x_approx` onto an exact rational point
`x* in ℤ^|I| × ℚ^|C|` with zero constraint violation (`0 // 1`):
1. Snaps discrete variables `x_I*` to integers within their exact bounds.
2. Evaluates all binary indicator controllers deterministically.
3. Solves the resulting continuous LP over `x_C` with `lp_optimizer` to identify an optimal vertex
   basis `B`, solves `B * x_B* = rhs_B` in exact rational arithmetic over `ℚ`, and verifies `0 // 1`
   violation via `audit_primal`.
"""
function rationalize_primal(
  em::ExactModel,
  x_approx;
  lp_optimizer = HiGHS.Optimizer,
  optimize_continuous::Bool = true,
  tol::ExactRational = BigInt(1) // BigInt(1_000_000),
)
  x_cand = copy(_extract_x_vector(em, x_approx))
  n = length(em.c)

  # Snap discrete variables to exact integers clamped to exact bounds
  x_star = copy(x_cand)
  for j in em.int_vars
    z = round(BigInt, x_star[j])
    if isfinite(em.lvar[j])
      z = max(z, ceil(BigInt, em.lvar[j]))
    end
    if isfinite(em.uvar[j])
      z = min(z, floor(BigInt, em.uvar[j]))
    end
    x_star[j] = z // BigInt(1)
  end

  if isempty(em.cont_vars)
    rep = audit_primal(em, x_star; tol = tol)
    st = rep.is_exact_feasible ? :exact_pure_integer : :infeasible_integer_assignment
    return RationalizeReport(x_star, rep, st, 0)
  end

  # If already exact and caller does not request continuous re-optimization, return immediately
  if !optimize_continuous
    rep0 = audit_primal(em, x_star; tol = tol)
    rep0.is_exact_feasible && return RationalizeReport(x_star, rep0, :already_exact, 0)
  end

  # Determine all active rows (unconditional linear rows + triggered indicators)
  active_rows = copy(em.lin_rows)
  for ind in em.indicators
    if x_star[ind.binvar] == ind.active_val
      push!(active_rows, ind.row)
    end
  end

  nC = length(em.cont_vars)
  is_cont = falses(n)
  cont_pos = zeros(Int, n)
  for (q, j) in enumerate(em.cont_vars)
    is_cont[j] = true
    cont_pos[j] = q
  end

  # Compute exact RHS shifts from fixed discrete variables and filter rows touching C
  cont_rows_idx = Int[]
  rhs_lo = ExactRational[]
  rhs_hi = ExactRational[]
  row_triplets_I = Int[]
  row_triplets_J = Int[]
  row_triplets_V = ExactRational[]

  for r in active_rows
    int_contrib = zero(ExactRational)
    has_cont_nz = false
    for p in nzrange(em.AT, r)
      j = em.AT.rowval[p]
      val = em.AT.nzval[p]
      if is_cont[j]
        has_cont_nz = true
      elseif !iszero(x_star[j])
        int_contrib += val * x_star[j]
      end
    end
    has_cont_nz || continue

    push!(cont_rows_idx, r)
    p_row = length(cont_rows_idx)
    lo_r = isfinite(em.lcon[r]) ? (em.lcon[r] - int_contrib) : NEG_INF
    hi_r = isfinite(em.ucon[r]) ? (em.ucon[r] - int_contrib) : POS_INF
    push!(rhs_lo, lo_r)
    push!(rhs_hi, hi_r)

    for p in nzrange(em.AT, r)
      j = em.AT.rowval[p]
      if is_cont[j]
        push!(row_triplets_I, p_row)
        push!(row_triplets_J, cont_pos[j])
        push!(row_triplets_V, em.AT.nzval[p])
      end
    end
  end

  mC = length(cont_rows_idx)
  AC = sparse(row_triplets_I, row_triplets_J, row_triplets_V, mC, nC)

  # Build and solve floating-point continuous LP
  lp = Model(lp_optimizer)
  set_silent(lp)

  w = Vector{VariableRef}(undef, nC)
  for q = 1:nC
    j = em.cont_vars[q]
    v = @variable(lp)
    isfinite(em.lvar[j]) && set_lower_bound(v, Float64(em.lvar[j]))
    isfinite(em.uvar[j]) && set_upper_bound(v, Float64(em.uvar[j]))
    w[q] = v
  end

  ACT = sparse(transpose(AC))
  con_refs = Vector{ConstraintRef}(undef, mC)
  con_kinds = Vector{Symbol}(undef, mC)
  for p_row = 1:mC
    expr = AffExpr(0.0)
    for nz_p in nzrange(ACT, p_row)
      q = ACT.rowval[nz_p]
      add_to_expression!(expr, Float64(ACT.nzval[nz_p]), w[q])
    end
    lo_p = rhs_lo[p_row]
    hi_p = rhs_hi[p_row]
    if lo_p == hi_p
      con_refs[p_row] = @constraint(lp, expr == Float64(lo_p))
      con_kinds[p_row] = :eq
    elseif isfinite(lo_p) && isfinite(hi_p)
      con_refs[p_row] = @constraint(lp, Float64(lo_p) <= expr <= Float64(hi_p))
      con_kinds[p_row] = :interval
    elseif isfinite(lo_p)
      con_refs[p_row] = @constraint(lp, expr >= Float64(lo_p))
      con_kinds[p_row] = :ge
    else
      con_refs[p_row] = @constraint(lp, expr <= Float64(hi_p))
      con_kinds[p_row] = :le
    end
  end

  obj_c = AffExpr(0.0)
  if optimize_continuous
    for q = 1:nC
      cj = em.c[em.cont_vars[q]]
      !iszero(cj) && add_to_expression!(obj_c, Float64(cj), w[q])
    end
  end
  if em.objsense == :max
    @objective(lp, Max, obj_c)
  else
    @objective(lp, Min, obj_c)
  end

  optimize!(lp)
  term = termination_status(lp)
  if term != MOI.OPTIMAL && term != MOI.LOCALLY_SOLVED
    rep_fail = audit_primal(em, x_star; tol = tol)
    return RationalizeReport(x_star, rep_fail, :continuous_lp_infeasible, 0)
  end

  # Extract basis statuses and assemble exact rational system B * w_B = b_B
  w_exact = zeros(ExactRational, nC)
  basic_vars = Int[]
  basis_ok = true

  try
    for q = 1:nC
      j = em.cont_vars[q]
      vst = MOI.get(lp, MOI.VariableBasisStatus(), w[q])
      if vst == MOI.BASIC
        push!(basic_vars, q)
      elseif vst == MOI.NONBASIC_AT_LOWER
        w_exact[q] = isfinite(em.lvar[j]) ? em.lvar[j] : zero(ExactRational)
      elseif vst == MOI.NONBASIC_AT_UPPER
        w_exact[q] = isfinite(em.uvar[j]) ? em.uvar[j] : zero(ExactRational)
      elseif vst == MOI.NONBASIC
        if isfinite(em.lvar[j]) && em.lvar[j] == em.uvar[j]
          w_exact[q] = em.lvar[j]
        elseif isfinite(em.lvar[j])
          w_exact[q] = em.lvar[j]
        elseif isfinite(em.uvar[j])
          w_exact[q] = em.uvar[j]
        else
          w_exact[q] = zero(ExactRational)
        end
      else
        # SUPER_BASIC
        w_exact[q] = x_star[j]
      end
    end

    tight_rows = Int[]
    tight_rhs = ExactRational[]
    for p_row = 1:mC
      cst = MOI.get(lp, MOI.ConstraintBasisStatus(), con_refs[p_row])
      if cst != MOI.BASIC
        push!(tight_rows, p_row)
        kind = con_kinds[p_row]
        if kind == :eq || kind == :ge
          push!(tight_rhs, rhs_lo[p_row])
        elseif kind == :le
          push!(tight_rhs, rhs_hi[p_row])
        else
          # :interval
          if cst == MOI.NONBASIC_AT_LOWER
            push!(tight_rhs, rhs_lo[p_row])
          elseif cst == MOI.NONBASIC_AT_UPPER
            push!(tight_rhs, rhs_hi[p_row])
          else
            val_f = value(con_refs[p_row])
            d_lo = abs(val_f - Float64(rhs_lo[p_row]))
            d_hi = abs(val_f - Float64(rhs_hi[p_row]))
            push!(tight_rhs, d_lo <= d_hi ? rhs_lo[p_row] : rhs_hi[p_row])
          end
        end
      end
    end

    k = length(basic_vars)
    if k != length(tight_rows)
      basis_ok = false
    elseif k > 0
      is_bvar = falses(nC)
      for q in basic_vars
        is_bvar[q] = true
      end
      nonbasic_contrib = AC[tight_rows, :] * w_exact
      rhs_B = tight_rhs .- nonbasic_contrib
      B_mat = AC[tight_rows, basic_vars]
      w_B = solve_exact_linear_system(B_mat, rhs_B)
      for (idx, q) in enumerate(basic_vars)
        w_exact[q] = w_B[idx]
      end
    end
  catch
    basis_ok = false
  end

  if basis_ok
    x_try = copy(x_star)
    for q = 1:nC
      x_try[em.cont_vars[q]] = w_exact[q]
    end
    rep_try = audit_primal(em, x_try; tol = tol)
    if rep_try.is_exact_feasible
      return RationalizeReport(x_try, rep_try, :exact_basis_rationalized, length(basic_vars))
    end
  end

  # Fallback: use GenericModel{Rational{BigInt}} exact active-set Phase-I/II simplex on moderate nC
  if nC <= 200 && mC <= 400
    w_simp, ok_simp = _exact_rational_lp_fallback(
      AC,
      rhs_lo,
      rhs_hi,
      em.lvar[em.cont_vars],
      em.uvar[em.cont_vars],
      optimize_continuous ? (em.objsense == :max ? -em.c[em.cont_vars] : em.c[em.cont_vars]) :
      zeros(ExactRational, nC),
    )
    if ok_simp
      for q = 1:nC
        x_star[em.cont_vars[q]] = w_simp[q]
      end
      rep_fb = audit_primal(em, x_star; tol = tol)
      if rep_fb.is_exact_feasible
        return RationalizeReport(x_star, rep_fb, :exact_simplex_rationalized, nC)
      end
    end
  end

  # Last resort: convert solver Float64 primal values and report exact violation
  for q = 1:nC
    x_star[em.cont_vars[q]] = _to_exact_rational(value(w[q]))
  end
  rep_float = audit_primal(em, x_star; tol = tol)
  return RationalizeReport(x_star, rep_float, :float_fallback, length(basic_vars))
end

# Compact exact rational two-phase Bland's-rule simplex over Q for degenerate continuous subproblems
function _exact_rational_lp_fallback(
  AC::SparseMatrixCSC{ExactRational, Int},
  r_lo::Vector{ExactRational},
  r_hi::Vector{ExactRational},
  v_lo::Vector{ExactRational},
  v_hi::Vector{ExactRational},
  c_min::Vector{ExactRational},
)
  mC, nC = size(AC)
  # Express each variable w_q in standard non-negative form:
  # - lower-bounded l_q > -Inf: w_q = l_q + y_q^+ (y_q^+ >= 0), plus upper bound y_q^+ <= u_q - l_q if u_q < Inf
  # - only upper-bounded u_q < Inf: w_q = u_q - y_q^- (y_q^- >= 0)
  # - free: w_q = y_q^+ - y_q^- (y_q^+, y_q^- >= 0)
  col_map = Vector{Tuple{Symbol, ExactRational, Int, Int}}(undef, nC)
  std_cols = Vector{Vector{ExactRational}}()
  std_c = ExactRational[]
  ub_rows = Tuple{Int, ExactRational}[]

  # Accumulate constant shift from variable offsets
  offset_w = zeros(ExactRational, nC)
  for q = 1:nC
    lo, hi = v_lo[q], v_hi[q]
    col_vec = Vector{ExactRational}(AC[:, q])
    if isfinite(lo)
      offset_w[q] = lo
      push!(std_cols, col_vec)
      idx_pos = length(std_cols)
      push!(std_c, c_min[q])
      col_map[q] = (:shift_lo, lo, idx_pos, 0)
      if isfinite(hi)
        hi < lo && return (zeros(ExactRational, nC), false)
        push!(ub_rows, (idx_pos, hi - lo))
      end
    elseif isfinite(hi)
      offset_w[q] = hi
      push!(std_cols, -col_vec)
      idx_neg = length(std_cols)
      push!(std_c, -c_min[q])
      col_map[q] = (:shift_hi, hi, idx_neg, 0)
    else
      push!(std_cols, col_vec)
      idx_pos = length(std_cols)
      push!(std_c, c_min[q])
      push!(std_cols, -col_vec)
      idx_neg = length(std_cols)
      push!(std_c, -c_min[q])
      col_map[q] = (:free, zero(ExactRational), idx_pos, idx_neg)
    end
  end

  shift_rhs = AC * offset_w
  # Build equality system M * y = b, y >= 0 by adding slacks
  eq_rows = Vector{Tuple{Int, ExactRational, Symbol}}() # (orig_row_or_ub, rhs, :eq | :le | :ge | :ub)
  for i = 1:mC
    lo_s = isfinite(r_lo[i]) ? (r_lo[i] - shift_rhs[i]) : NEG_INF
    hi_s = isfinite(r_hi[i]) ? (r_hi[i] - shift_rhs[i]) : POS_INF
    if lo_s == hi_s
      push!(eq_rows, (i, lo_s, :eq))
    else
      isfinite(lo_s) && push!(eq_rows, (i, lo_s, :ge))
      isfinite(hi_s) && push!(eq_rows, (i, hi_s, :le))
    end
  end
  for (u_idx, u_val) in ub_rows
    push!(eq_rows, (u_idx, u_val, :ub))
  end

  m_eq = length(eq_rows)
  n_struct = length(std_cols)
  n_slacks = count(e -> e[3] != :eq, eq_rows)
  n_tot = n_struct + n_slacks

  M = zeros(ExactRational, m_eq, n_tot)
  b = zeros(ExactRational, m_eq)
  c_full = vcat(std_c, zeros(ExactRational, n_slacks))

  slack_cursor = n_struct
  for (r_idx, (src_i, rhs_val, kind)) in enumerate(eq_rows)
    if kind == :ub
      M[r_idx, src_i] = one(ExactRational)
      slack_cursor += 1
      M[r_idx, slack_cursor] = one(ExactRational)
      b[r_idx] = rhs_val
    else
      for j = 1:n_struct
        M[r_idx, j] = std_cols[j][src_i]
      end
      if kind == :le
        slack_cursor += 1
        M[r_idx, slack_cursor] = one(ExactRational)
      elseif kind == :ge
        slack_cursor += 1
        M[r_idx, slack_cursor] = ExactRational(-1)
      end
      b[r_idx] = rhs_val
    end
    if b[r_idx] < zero(ExactRational)
      M[r_idx, :] .*= ExactRational(-1)
      b[r_idx] = -b[r_idx]
    end
  end

  if m_eq == 0
    y_zero = zeros(ExactRational, n_tot)
    return (_reconstruct_w(col_map, y_zero), true)
  end

  # Phase I: append m_eq artificial variables
  M_p1 = hcat(M, Matrix{ExactRational}(I, m_eq, m_eq))
  basis = collect((n_tot + 1):(n_tot + m_eq))
  c_p1 = vcat(zeros(ExactRational, n_tot), ones(ExactRational, m_eq))

  ok1, basis, y_p1 = _bland_simplex!(M_p1, b, c_p1, basis, 5_000)
  (!ok1 || dot(c_p1, y_p1) > zero(ExactRational)) && return (zeros(ExactRational, nC), false)

  # Pivot any zero-valued artificial variable out of the basis or drop redundant rows
  keep_rows = Int[]
  clean_basis = Int[]
  for i = 1:m_eq
    if basis[i] > n_tot
      B_inv_row = (lu(M_p1[:, basis]) \ Matrix{ExactRational}(I, m_eq, m_eq))[i, :]
      piv_j = 0
      for j = 1:n_tot
        if !iszero(dot(B_inv_row, M_p1[:, j])) && !(j in basis)
          piv_j = j
          break
        end
      end
      if piv_j > 0
        basis[i] = piv_j
        push!(keep_rows, i)
        push!(clean_basis, piv_j)
      end
    else
      push!(keep_rows, i)
      push!(clean_basis, basis[i])
    end
  end

  if isempty(keep_rows)
    y_zero = zeros(ExactRational, n_tot)
    return (_reconstruct_w(col_map, y_zero), true)
  end

  M_p2 = M[keep_rows, :]
  b_p2 = b[keep_rows]
  ok2, _, y_p2 = _bland_simplex!(M_p2, b_p2, c_full, clean_basis, 5_000)
  ok2 || return (zeros(ExactRational, nC), false)

  return (_reconstruct_w(col_map, y_p2), true)
end

function _reconstruct_w(col_map, y::Vector{ExactRational})
  nC = length(col_map)
  w = Vector{ExactRational}(undef, nC)
  for q = 1:nC
    kind, off, idx1, idx2 = col_map[q]
    if kind == :shift_lo
      w[q] = off + y[idx1]
    elseif kind == :shift_hi
      w[q] = off - y[idx1]
    else
      w[q] = y[idx1] - y[idx2]
    end
  end
  return w
end

function _bland_simplex!(
  M::Matrix{ExactRational},
  b::Vector{ExactRational},
  c::Vector{ExactRational},
  basis::Vector{Int},
  max_iter::Int,
)
  m, n = size(M)
  in_basis = falses(n)
  for j in basis
    in_basis[j] = true
  end

  for _ = 1:max_iter
    F = lu(M[:, basis]; check = false)
    issuccess(F) || return (false, basis, zeros(ExactRational, n))
    x_B = F \ b
    y_dual = transpose(M[:, basis]) \ c[basis]

    # Bland's rule: smallest index j with negative reduced cost
    enter_j = 0
    for j = 1:n
      in_basis[j] && continue
      rc = c[j] - dot(M[:, j], y_dual)
      if rc < zero(ExactRational)
        enter_j = j
        break
      end
    end

    if enter_j == 0
      x_full = zeros(ExactRational, n)
      x_full[basis] = x_B
      return (true, basis, x_full)
    end

    d = F \ M[:, enter_j]
    leave_pos = 0
    min_ratio = POS_INF
    for i = 1:m
      if d[i] > zero(ExactRational)
        ratio = x_B[i] / d[i]
        if ratio < min_ratio || (ratio == min_ratio && basis[i] < basis[leave_pos])
          min_ratio = ratio
          leave_pos = i
        end
      end
    end
    leave_pos == 0 && return (false, basis, zeros(ExactRational, n))

    in_basis[basis[leave_pos]] = false
    basis[leave_pos] = enter_j
    in_basis[enter_j] = true
  end

  return (false, basis, zeros(ExactRational, n))
end

"""
    UnboundedRayReport

Exact rational certification result for an unbounded mixed-integer ray `x* + alpha * d*`
(`alpha in ℤ_+` when discrete variables participate in `d*`, or `alpha in ℝ_+` when `supp(d*) ⊆ C`).
"""
struct UnboundedRayReport
  is_valid_unbounded_ray::Bool
  primal_feasible::Bool
  ray_discrete_valid::Bool
  ray_bounds_valid::Bool
  ray_recession_valid::Bool
  ray_improves_objective::Bool
  is_continuous_ray::Bool
  directional_slope::ExactRational
  failure_reason::String
end

"""
    verify_unbounded_ray(em::ExactModel, x_in, d_in) -> UnboundedRayReport

Certify in exact arithmetic over `ℚ` that `x*` is feasible for `em` and `d*` is a valid
mixed-integer recession ray (`d_I* in ℤ^|I|`, compatible with variable bounds, indicator
activations, and constraint recession cone) along which the objective diverges strictly
towards `-∞` (for `:min`) or `+∞` (for `:max`) for all steps `alpha in ℤ_+`.
"""
function verify_unbounded_ray(em::ExactModel, x_in, d_in)
  x = _extract_x_vector(em, x_in)
  d = _extract_x_vector(em, d_in)
  n = length(em.c)

  p_rep = audit_primal(em, x)
  if !p_rep.is_exact_feasible
    return UnboundedRayReport(
      false,
      false,
      false,
      false,
      false,
      false,
      false,
      zero(ExactRational),
      "Base point x* is not exact-feasible (max_violation = $(p_rep.max_violation))",
    )
  end

  # Check integrality of ray on discrete variables
  is_cont_ray = true
  for j in em.int_vars
    if !iszero(d[j])
      is_cont_ray = false
      if denominator(d[j]) != 1
        return UnboundedRayReport(
          false,
          true,
          false,
          false,
          false,
          false,
          false,
          zero(ExactRational),
          "Integer variable $(em.varnames[j]) has non-integral ray component $(d[j])",
        )
      end
    end
  end

  # Check variable bounds recession cone (automatically forces d[binvar] == 0 on [0, 1] indicators!)
  for j = 1:n
    if isfinite(em.lvar[j]) && d[j] < zero(ExactRational)
      return UnboundedRayReport(
        false,
        true,
        true,
        false,
        false,
        false,
        is_cont_ray,
        zero(ExactRational),
        "Variable $(em.varnames[j]) has finite lower bound $(em.lvar[j]) but d[j] = $(d[j]) < 0",
      )
    end
    if isfinite(em.uvar[j]) && d[j] > zero(ExactRational)
      return UnboundedRayReport(
        false,
        true,
        true,
        false,
        false,
        false,
        is_cont_ray,
        zero(ExactRational),
        "Variable $(em.varnames[j]) has finite upper bound $(em.uvar[j]) but d[j] = $(d[j]) > 0",
      )
    end
  end

  # Check recession cone on unconditional rows and active indicator rows
  Ad = em.A * d
  active_rows = copy(em.lin_rows)
  for ind in em.indicators
    if !iszero(d[ind.binvar])
      return UnboundedRayReport(
        false,
        true,
        true,
        false,
        false,
        false,
        is_cont_ray,
        zero(ExactRational),
        "Indicator binary controller $(em.varnames[ind.binvar]) has nonzero ray step $(d[ind.binvar])",
      )
    end
    x[ind.binvar] == ind.active_val && push!(active_rows, ind.row)
  end

  for i in active_rows
    if isfinite(em.lcon[i]) && Ad[i] < zero(ExactRational)
      return UnboundedRayReport(
        false,
        true,
        true,
        true,
        false,
        false,
        is_cont_ray,
        zero(ExactRational),
        "Row $(em.connames[i]) has finite lower bound $(em.lcon[i]) but (A*d)[i] = $(Ad[i]) < 0",
      )
    end
    if isfinite(em.ucon[i]) && Ad[i] > zero(ExactRational)
      return UnboundedRayReport(
        false,
        true,
        true,
        true,
        false,
        false,
        is_cont_ray,
        zero(ExactRational),
        "Row $(em.connames[i]) has finite upper bound $(em.ucon[i]) but (A*d)[i] = $(Ad[i]) > 0",
      )
    end
  end

  slope = dot(em.c, d)
  improves = em.objsense == :max ? (slope > zero(ExactRational)) : (slope < zero(ExactRational))
  reason =
    improves ? "" : "Objective directional slope c'd = $slope does not improve $(em.objsense)"

  return UnboundedRayReport(improves, true, true, true, true, improves, is_cont_ray, slope, reason)
end
