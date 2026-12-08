"""
    IndicatorRow{T}

Conditional indicator constraint `x[binvar] == active_val ==> lhs <= (A * x)[row] <= rhs`.
"""
struct IndicatorRow{T}
  row::Int
  binvar::Int
  active_val::Int
  rtype::QPSReader.RowType
  lhs::T
  rhs::T
end

"""
    ExactModel

Raw, unpresolved rational representation of a Mixed-Integer Linear Program over `ℚ`
(`Rational{BigInt}`), explicitly partitioning unconditional linear rows (`lin_rows`)
from indicator-controlled rows (`indicators`) and discrete variables (`int_vars`)
from continuous variables (`cont_vars`).
"""
struct ExactModel
  name::String
  mps_sha256::String
  objsense::Symbol
  c0::ExactRational
  c::Vector{ExactRational}
  A::SparseMatrixCSC{ExactRational, Int}
  AT::SparseMatrixCSC{ExactRational, Int}
  lcon::Vector{ExactRational}
  ucon::Vector{ExactRational}
  lvar::Vector{ExactRational}
  uvar::Vector{ExactRational}
  vartypes::Vector{QPSReader.VariableType}
  contypes::Vector{QPSReader.RowType}
  lin_rows::Vector{Int}
  is_ind_row::BitVector
  indicators::Vector{IndicatorRow{ExactRational}}
  int_vars::Vector{Int}
  cont_vars::Vector{Int}
  is_integer::BitVector
  varnames::Vector{String}
  connames::Vector{String}
  varindices::Dict{String, Int}
  conindices::Dict{String, Int}
end

function Base.show(io::IO, em::ExactModel)
  print(
    io,
    "ExactModel(\"$(em.name)\", sense=:$(em.objsense), nvar=$(length(em.c)) ",
    "[int=$(length(em.int_vars)), cont=$(length(em.cont_vars))], ",
    "ncon=$(size(em.A, 1)) [lin=$(length(em.lin_rows)), ind=$(length(em.indicators))], ",
    "nnz=$(nnz(em.A)))",
  )
end

function ExactModel(qps::QPSData{ExactRational}; mps_sha256::String = "")
  m = qps.ncon
  n = qps.nvar
  sense = qps.objsense == :max ? :max : :min

  A = sparse(qps.arows, qps.acols, qps.avals, m, n)
  AT = sparse(transpose(A))

  is_ind = falses(m)
  indicators = Vector{IndicatorRow{ExactRational}}(undef, length(qps.indrows))
  for k in eachindex(qps.indrows)
    r = qps.indrows[k]
    v = qps.indvars[k]
    act = qps.indvals[k]
    is_ind[r] = true
    indicators[k] =
      IndicatorRow{ExactRational}(r, v, act, qps.contypes[r], qps.lcon[r], qps.ucon[r])
  end

  lin_rows = Int[i for i = 1:m if !is_ind[i]]
  int_vars = Int[]
  cont_vars = Int[]
  is_int = falses(n)
  for j = 1:n
    vt = qps.vartypes[j]
    if vt == QPSReader.VTYPE_Binary || vt == QPSReader.VTYPE_Integer
      push!(int_vars, j)
      is_int[j] = true
    else
      push!(cont_vars, j)
    end
  end

  prob_name = something(qps.name, "unnamed")
  return ExactModel(
    prob_name,
    mps_sha256,
    sense,
    qps.c0,
    copy(qps.c),
    A,
    AT,
    copy(qps.lcon),
    copy(qps.ucon),
    copy(qps.lvar),
    copy(qps.uvar),
    copy(qps.vartypes),
    copy(qps.contypes),
    lin_rows,
    is_ind,
    indicators,
    int_vars,
    cont_vars,
    is_int,
    copy(qps.varnames),
    copy(qps.connames),
    copy(qps.varindices),
    copy(qps.conindices),
  )
end

"""
    load_exact_model(path::AbstractString; mpsformat::Symbol = :free)
    load_exact_model(io::IO; mpsformat::Symbol = :free, mps_sha256::String = "")

Stream an `.mps`, `.qps`, `.sif`, or gzip-compressed `.mps.gz` file directly into an `ExactModel`
over `Rational{BigInt}` without IEEE-754 floating-point intermediates.
"""
function load_exact_model(path::AbstractString; mpsformat::Symbol = :free)
  isfile(path) || throw(ArgumentError("MPS file not found: $path"))
  file_sha = bytes2hex(open(sha256, path, "r"))
  qps = if endswith(lowercase(path), ".gz")
    open(path, "r") do raw_io
      stream = GzipDecompressorStream(raw_io)
      try
        readqps(ExactRational, stream; mpsformat = mpsformat)
      finally
        close(stream)
      end
    end
  else
    readqps(ExactRational, path; mpsformat = mpsformat)
  end
  return ExactModel(qps; mps_sha256 = file_sha)
end

function load_exact_model(io::IO; mpsformat::Symbol = :free, mps_sha256::String = "")
  qps = readqps(ExactRational, io; mpsformat = mpsformat)
  return ExactModel(qps; mps_sha256 = mps_sha256)
end

"""
    to_jump_exact(em::ExactModel) -> JuMP.GenericModel{Rational{BigInt}}

Construct a lossless `JuMP.GenericModel{Rational{BigInt}}` twin of `em`, mapping discrete domains
to `MOI.ZeroOne` / `MOI.Integer` and `INDICATORS` to `MOI.Indicator{ACTIVATE_ON_ONE | ACTIVATE_ON_ZERO}`.
"""
function to_jump_exact(em::ExactModel)
  jm = GenericModel{ExactRational}()
  n = length(em.c)
  x = Vector{GenericVariableRef{ExactRational}}(undef, n)

  for j = 1:n
    v = @variable(jm, base_name = em.varnames[j])
    isfinite(em.lvar[j]) && set_lower_bound(v, em.lvar[j])
    isfinite(em.uvar[j]) && set_upper_bound(v, em.uvar[j])
    vt = em.vartypes[j]
    if vt == QPSReader.VTYPE_Binary
      set_binary(v)
    elseif vt == QPSReader.VTYPE_Integer
      set_integer(v)
    end
    x[j] = v
  end

  # Helper to build exact affine expression for row r using cached transpose AT
  function _row_expr(r::Int)
    expr = GenericAffExpr{ExactRational, GenericVariableRef{ExactRational}}(zero(ExactRational))
    for p in nzrange(em.AT, r)
      j = em.AT.rowval[p]
      val = em.AT.nzval[p]
      add_to_expression!(expr, val, x[j])
    end
    return expr
  end

  for i in em.lin_rows
    expr = _row_expr(i)
    lo = em.lcon[i]
    hi = em.ucon[i]
    cname = em.connames[i]
    if lo == hi
      @constraint(jm, expr == lo, base_name = cname)
    elseif isfinite(lo) && isfinite(hi)
      @constraint(jm, lo <= expr <= hi, base_name = cname)
    elseif isfinite(lo)
      @constraint(jm, expr >= lo, base_name = cname)
    elseif isfinite(hi)
      @constraint(jm, expr <= hi, base_name = cname)
    end
  end

  for ind in em.indicators
    expr = _row_expr(ind.row)
    z = x[ind.binvar]
    cname = em.connames[ind.row]
    set_obj = if ind.rtype == QPSReader.RTYPE_EqualTo
      MOI.EqualTo(ind.lhs)
    elseif ind.rtype == QPSReader.RTYPE_LessThan
      MOI.LessThan(ind.rhs)
    else
      MOI.GreaterThan(ind.lhs)
    end
    vec_func =
      MOI.Utilities.vectorize([JuMP.moi_function(one(ExactRational) * z), JuMP.moi_function(expr)])
    ind_set = if ind.active_val == 1
      MOI.Indicator{MOI.ACTIVATE_ON_ONE}(set_obj)
    else
      MOI.Indicator{MOI.ACTIVATE_ON_ZERO}(set_obj)
    end
    c_idx = MOI.add_constraint(backend(jm), vec_func, ind_set)
    MOI.set(backend(jm), MOI.ConstraintName(), c_idx, cname)
  end

  obj_expr = GenericAffExpr{ExactRational, GenericVariableRef{ExactRational}}(em.c0)
  for j = 1:n
    !iszero(em.c[j]) && add_to_expression!(obj_expr, em.c[j], x[j])
  end
  if em.objsense == :max
    @objective(jm, Max, obj_expr)
  else
    @objective(jm, Min, obj_expr)
  end

  return jm
end

"""
    neumaier_shcherbina_mip(; n::Int = 20, s::Int = 6) -> ExactModel

Construct the Section 2 pathological pure-integer linear program (Equation (1), p. 285) of
Neumaier & Shcherbina (*Math. Program.*, 99:283–296, 2004):

    min  -x_n
    s.t. (s + 1) x_1 - x_2 >= s - 1
         -s x_{i-1} + (s + 1) x_i - x_{i+1} >= (-1)^i (s + 1)   for i = 2 : (n - 1)
         -s x_{n-2} - (3s - 1) x_{n-1} + 3 x_n >= -(5s - 7)
         0 <= x_i <= 10     for i = 1 : min(13, n)
         0 <= x_i <= 10^6   for i = 14 : n
         x_i in Z

For even `n` (default `n = 20, s = 6`), `x* = (1, 2, 1, 2, ..., 1, 2)` satisfies all `n`
inequalities at exact equality with objective `-2`, while floating-point solvers suffer from
extreme ill-conditioning (`kappa ~ s^(n-1)`).
"""
function neumaier_shcherbina_mip(; n::Int = 20, s::Int = 6)
  n >= 4 || throw(ArgumentError("n must be >= 4, got $n"))
  s >= 2 || throw(ArgumentError("s must be >= 2, got $s"))

  qps = QPSData{ExactRational}()
  qps.nvar = n
  qps.ncon = n
  qps.objsense = :min
  qps.name = "NeumaierShcherbina_n$(n)_s$(s)"
  qps.objname = "OBJ"
  qps.c0 = zero(ExactRational)
  qps.c = zeros(ExactRational, n)
  qps.c[n] = ExactRational(-1)

  qps.varnames = ["x$j" for j = 1:n]
  qps.connames = ["c$i" for i = 1:n]
  for j = 1:n
    qps.varindices[qps.varnames[j]] = j
  end
  for i = 1:n
    qps.conindices[qps.connames[i]] = i
  end

  qps.lvar = fill(zero(ExactRational), n)
  qps.uvar = [j <= 13 ? ExactRational(10) : ExactRational(1_000_000) for j = 1:n]
  qps.vartypes = fill(QPSReader.VTYPE_Integer, n)
  qps.contypes = fill(QPSReader.RTYPE_GreaterThan, n)

  qps.lcon = Vector{ExactRational}(undef, n)
  qps.ucon = fill(POS_INF, n)

  # Row 1: (s + 1) x_1 - x_2 >= s - 1
  push!(qps.arows, 1, 1)
  push!(qps.acols, 1, 2)
  push!(qps.avals, ExactRational(s + 1), ExactRational(-1))
  qps.lcon[1] = ExactRational(s - 1)

  # Rows 2 .. n-1: -s x_{i-1} + (s + 1) x_i - x_{i+1} >= (-1)^i (s + 1)
  for i = 2:(n - 1)
    push!(qps.arows, i, i, i)
    push!(qps.acols, i - 1, i, i + 1)
    push!(qps.avals, ExactRational(-s), ExactRational(s + 1), ExactRational(-1))
    sgn = iseven(i) ? 1 : -1
    qps.lcon[i] = ExactRational(sgn * (s + 1))
  end

  # Row n: -s x_{n-2} - (3s - 1) x_{n-1} + 3 x_n >= -(5s - 7)
  push!(qps.arows, n, n, n)
  push!(qps.acols, n - 2, n - 1, n)
  push!(qps.avals, ExactRational(-s), ExactRational(-(3 * s - 1)), ExactRational(3))
  qps.lcon[n] = ExactRational(-(5 * s - 7))

  return ExactModel(qps)
end
