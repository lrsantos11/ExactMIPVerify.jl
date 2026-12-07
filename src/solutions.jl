"""
    ParsedSolution

Exact rational vector `x` parsed from a solver or MIPLIB solution file, together with any
header-reported objective value and metadata flags.
"""
struct ParsedSolution
  x::Vector{ExactRational}
  reported_obj::Union{Nothing, ExactRational}
  assigned_count::Int
  is_infeasible_marker::Bool
end

function _parse_exact_token(raw::AbstractString)
  s = strip(raw)
  if occursin('/', s) && !occursin("//", s)
    parts = split(s, '/')
    length(parts) == 2 || throw(ArgumentError("Invalid fraction literal: $raw"))
    return parse(BigInt, strip(parts[1])) // parse(BigInt, strip(parts[2]))
  end
  return QPSReader._parse_val(ExactRational, s)
end

function _to_exact_rational(v::ExactRational)
  return v
end
function _to_exact_rational(v::Rational{I}) where {I <: Integer}
  return BigInt(numerator(v)) // BigInt(denominator(v))
end
function _to_exact_rational(v::Integer)
  return BigInt(v) // BigInt(1)
end
function _to_exact_rational(v::AbstractFloat)
  isfinite(v) || return (v > 0 ? POS_INF : NEG_INF)
  # Parse decimal string representation so 0.1 in JSON/Float prints as 1//10 rather than IEEE dyadic
  return _parse_exact_token(string(v))
end
function _to_exact_rational(v::AbstractString)
  return _parse_exact_token(v)
end

"""
    read_solution(em::ExactModel, source; missing_as_zero::Bool = true) -> ParsedSolution

Read a candidate solution from MIPLIB `.sol`/`.sol.gz`, Gurobi `.sol`/`.mst`, COPT `.sol`,
CPLEX XML `.sol`, `.exact.sol`, JSON files, `Dict`, or numeric vectors directly into `Rational{BigInt}`.
"""
function read_solution(em::ExactModel, vec::AbstractVector{<:Real}; missing_as_zero::Bool = true)
  n = length(em.c)
  length(vec) == n || throw(DimensionMismatch("Solution vector length $(length(vec)) != nvar $n"))
  x = ExactRational[_to_exact_rational(vec[j]) for j = 1:n]
  return ParsedSolution(x, nothing, n, false)
end

function read_solution(em::ExactModel, dict::AbstractDict; missing_as_zero::Bool = true)
  n = length(em.c)
  x = zeros(ExactRational, n)
  seen = falses(n)
  for (k, v) in dict
    j = get(em.varindices, String(k), 0)
    j == 0 && continue
    x[j] = _to_exact_rational(v)
    seen[j] = true
  end
  if !missing_as_zero && !all(seen)
    missing_idx = findfirst(!, seen)
    throw(ArgumentError("Missing variable $(em.varnames[missing_idx]) in solution dictionary"))
  end
  return ParsedSolution(x, nothing, count(seen), false)
end

function read_solution(em::ExactModel, path::AbstractString; missing_as_zero::Bool = true)
  isfile(path) || throw(ArgumentError("Solution file not found: $path"))
  lower = lowercase(path)
  if endswith(lower, ".json")
    obj = JSON3.read(read(path, String))
    vars_dict = haskey(obj, :variables) ? obj[:variables] : obj
    ps = read_solution(em, vars_dict; missing_as_zero = missing_as_zero)
    rep = haskey(obj, :objective) ? _to_exact_rational(obj[:objective]) : nothing
    return ParsedSolution(ps.x, rep, ps.assigned_count, ps.is_infeasible_marker)
  elseif endswith(lower, ".gz")
    return open(path, "r") do raw_io
      stream = GzipDecompressorStream(raw_io)
      try
        read_solution(em, stream; missing_as_zero = missing_as_zero)
      finally
        close(stream)
      end
    end
  else
    return open(path, "r") do io
      read_solution(em, io; missing_as_zero = missing_as_zero)
    end
  end
end

function read_solution(em::ExactModel, io::IO; missing_as_zero::Bool = true)
  n = length(em.c)
  x = zeros(ExactRational, n)
  seen = falses(n)
  reported_obj = nothing
  is_infeas = false

  xml_var_re = r"<variable\b[^>]*\bname=\"([^\"]+)\"[^>]*\bvalue=\"([^\"]+)\""
  xml_obj_re = r"\bobjectiveValue=\"([^\"]+)\""

  while !eof(io)
    raw_line = readline(io)
    line = strip(raw_line)
    isempty(line) && continue

    # Gurobi / COPT comment header: "# Objective value = 1.2345"
    if startswith(line, '#')
      m_obj = match(r"Objective value\s*=\s*([^\s]+)"i, line)
      if m_obj !== nothing
        tok = m_obj.captures[1]
        if !occursin("inf", lowercase(tok)) && !occursin("nan", lowercase(tok))
          reported_obj = _parse_exact_token(tok)
        end
      end
      continue
    end

    # CPLEX XML .sol format
    if startswith(line, '<')
      m_xo = match(xml_obj_re, line)
      if m_xo !== nothing
        reported_obj = _parse_exact_token(m_xo.captures[1])
      end
      m_xv = match(xml_var_re, line)
      if m_xv !== nothing
        j = get(em.varindices, m_xv.captures[1], 0)
        if j > 0
          x[j] = _parse_exact_token(m_xv.captures[2])
          seen[j] = true
        end
      end
      continue
    end

    # MIPLIB status markers ("=infeas=", "no solution", "unknown")
    low = lowercase(line)
    if startswith(low, "=infeas=") ||
       startswith(low, "no solution") ||
       startswith(low, "infeasible")
      is_infeas = true
      continue
    end

    tokens = split(line)
    length(tokens) >= 2 || continue
    vname, vtok = tokens[1], tokens[2]

    if vname == "=obj=" || lowercase(vname) == "objvalue"
      if !occursin("inf", lowercase(vtok))
        reported_obj = _parse_exact_token(vtok)
      end
      continue
    end

    j = get(em.varindices, vname, 0)
    if j > 0
      x[j] = _parse_exact_token(vtok)
      seen[j] = true
    end
  end

  if !is_infeas && !missing_as_zero && !all(seen)
    missing_idx = findfirst(!, seen)
    throw(ArgumentError("Missing variable $(em.varnames[missing_idx]) in solution stream"))
  end

  return ParsedSolution(x, reported_obj, count(seen), is_infeas)
end

"""
    write_exact_solution(path::AbstractString, em::ExactModel, x::AbstractVector{Rational{BigInt}}; skip_zeros::Bool = true)

Write a certified exact rational solution vector `x` to `.exact.sol` or `.exact.sol.gz`
using exact `num//den` literals (and `# Objective value` + `=obj=` header).
"""
function write_exact_solution(
  path::AbstractString,
  em::ExactModel,
  x::AbstractVector{ExactRational};
  skip_zeros::Bool = true,
)
  n = length(em.c)
  length(x) == n || throw(DimensionMismatch("x length $(length(x)) != $n"))
  obj_val = em.c0 + dot(em.c, x)

  function _write_body(io::IO)
    println(io, "# ExactMIPVerify certified rational solution for $(em.name)")
    println(io, "# Objective value (float64 preview) = $(Float64(obj_val))")
    println(io, "=obj= $(numerator(obj_val))//$(denominator(obj_val))")
    for j = 1:n
      val = x[j]
      (skip_zeros && iszero(val)) && continue
      if denominator(val) == 1
        println(io, "$(em.varnames[j]) $(numerator(val))")
      else
        println(io, "$(em.varnames[j]) $(numerator(val))//$(denominator(val))")
      end
    end
  end

  if endswith(lowercase(path), ".gz")
    open(path, "w") do raw_io
      stream = GzipCompressorStream(raw_io)
      try
        _write_body(stream)
      finally
        close(stream)
      end
    end
  else
    open(_write_body, path, "w")
  end
  return path
end
