# Official VIPR 1.0 (Cheung, Gleixner, Steffy) proof builder and pure-Julia exact proof checker.

struct _VIPRCon
  name::String
  sense::Char # 'L', 'G', 'E'
  rhs::ExactRational
  coeffs::Dict{Int, ExactRational} # 1-based variable index => nonzero value
end

struct _VIPRDer
  con::_VIPRCon
  rule::Symbol # :lin, :rnd, :asm, :uns
  terms::Vector{Tuple{Int, ExactRational}} # 0-based VIPR constraint idx => multiplier (for :lin / :rnd)
  uns_args::NTuple{4, Int} # (i1, l1, i2, l2) 0-based VIPR indices (for :uns)
end

"""
    VIPRBuilder

Algebraic proof-authoring DSL over an `ExactModel` (on its unconditional linear constraints and
variable bounds) that validates every derivation step on the fly in `Rational{BigInt}` and
serializes standard `VIPR 1.0` certificates checkable by both `verify_vipr` and C++ `viprchck`.
"""
mutable struct VIPRBuilder
  em::ExactModel
  base_cons::Vector{_VIPRCon}
  nbnd::Int
  lin_row_to_vipr::Dict{Tuple{Int, Char}, Int} # (orig_row_1based, 'L'|'G'|'E') => 0-based VIPR index
  var_lb_to_vipr::Dict{Int, Int}               # var_1based => 0-based VIPR index
  var_ub_to_vipr::Dict{Int, Int}               # var_1based => 0-based VIPR index
  rtp_infeasible::Bool
  rtp_lb::ExactRational                        # in full objective space (including c0)
  rtp_ub::ExactRational                        # in full objective space (including c0)
  solutions::Vector{Tuple{String, Vector{ExactRational}}}
  derivations::Vector{_VIPRDer}
  assumptions::Vector{Set{Int}}                # for every 0-based constraint (base + derived)
end

function VIPRBuilder(em::ExactModel)
  isempty(em.indicators) ||
    @warn "VIPR 1.0 only encodes unconditional linear constraints; indicator rows are omitted (valid relaxation)"

  base_cons = _VIPRCon[]
  lin_map = Dict{Tuple{Int, Char}, Int}()
  lb_map = Dict{Int, Int}()
  ub_map = Dict{Int, Int}()

  for r in em.lin_rows
    coeffs = Dict{Int, ExactRational}()
    for p in nzrange(em.AT, r)
      j = em.AT.rowval[p]
      val = em.AT.nzval[p]
      !iszero(val) && (coeffs[j] = val)
    end
    lo, hi = em.lcon[r], em.ucon[r]
    cname = replace(em.connames[r], r"\s+" => "_")
    if lo == hi
      idx0 = length(base_cons)
      push!(base_cons, _VIPRCon(cname, 'E', lo, coeffs))
      lin_map[(r, 'E')] = idx0
    else
      if isfinite(lo)
        idx0 = length(base_cons)
        push!(base_cons, _VIPRCon(cname * "_lb", 'G', lo, copy(coeffs)))
        lin_map[(r, 'G')] = idx0
      end
      if isfinite(hi)
        idx0 = length(base_cons)
        push!(base_cons, _VIPRCon(cname * "_ub", 'L', hi, copy(coeffs)))
        lin_map[(r, 'L')] = idx0
      end
    end
  end

  n = length(em.c)
  nbnd = 0
  for j = 1:n
    vname = replace(em.varnames[j], r"\s+" => "_")
    if isfinite(em.lvar[j]) && em.lvar[j] == em.uvar[j]
      idx0 = length(base_cons)
      push!(base_cons, _VIPRCon("bnd_fx_$vname", 'E', em.lvar[j], Dict(j => one(ExactRational))))
      lb_map[j] = idx0
      ub_map[j] = idx0
      nbnd += 1
    else
      if isfinite(em.lvar[j])
        idx0 = length(base_cons)
        push!(base_cons, _VIPRCon("bnd_lb_$vname", 'G', em.lvar[j], Dict(j => one(ExactRational))))
        lb_map[j] = idx0
        nbnd += 1
      end
      if isfinite(em.uvar[j])
        idx0 = length(base_cons)
        push!(base_cons, _VIPRCon("bnd_ub_$vname", 'L', em.uvar[j], Dict(j => one(ExactRational))))
        ub_map[j] = idx0
        nbnd += 1
      end
    end
  end

  assumps = [Set{Int}() for _ = 1:length(base_cons)]
  return VIPRBuilder(
    em,
    base_cons,
    nbnd,
    lin_map,
    lb_map,
    ub_map,
    false,
    NEG_INF,
    POS_INF,
    Tuple{String, Vector{ExactRational}}[],
    _VIPRDer[],
    assumps,
  )
end

function _get_vipr_con(vb::VIPRBuilder, idx0::Int)
  nb = length(vb.base_cons)
  (0 <= idx0 < nb + length(vb.derivations)) ||
    throw(BoundsError("VIPR 0-based constraint index $idx0 out of range"))
  return idx0 < nb ? vb.base_cons[idx0 + 1] : vb.derivations[idx0 - nb + 1].con
end

function set_vipr_infeasible_target!(vb::VIPRBuilder)
  vb.rtp_infeasible = true
  return vb
end

function set_vipr_bound_target!(vb::VIPRBuilder; lb::Real = NEG_INF, ub::Real = POS_INF)
  vb.rtp_infeasible = false
  vb.rtp_lb = _to_exact_rational(lb)
  vb.rtp_ub = _to_exact_rational(ub)
  return vb
end

function add_vipr_solution!(vb::VIPRBuilder, name::AbstractString, x_in)
  x = _extract_x_vector(vb.em, x_in)
  rep = audit_primal(vb.em, x)
  rep.is_exact_feasible ||
    throw(ArgumentError("Solution '$name' is not exact-feasible (max_viol = $(rep.max_violation))"))
  push!(vb.solutions, (replace(String(name), r"\s+" => "_"), copy(x)))
  return vb
end

"""
    add_assumption!(vb::VIPRBuilder, coeffs_dict_or_vec, sense::Char, rhs::Real; name = "asm") -> Int

Append a branching assumption constraint (`{ asm }`) and return its 0-based VIPR constraint index.
"""
function add_assumption!(
  vb::VIPRBuilder,
  coeffs_in,
  sense::Char,
  rhs_in::Real;
  name::AbstractString = "asm_$(length(vb.derivations) + 1)",
)
  sense in ('L', 'G', 'E') || throw(ArgumentError("sense must be 'L', 'G', or 'E'"))
  coeffs = _normalize_coeffs_dict(coeffs_in, length(vb.em.c))
  rhs = _to_exact_rational(rhs_in)
  idx0 = length(vb.base_cons) + length(vb.derivations)
  con = _VIPRCon(replace(String(name), r"\s+" => "_"), sense, rhs, coeffs)
  push!(vb.derivations, _VIPRDer(con, :asm, Tuple{Int, ExactRational}[], (0, 0, 0, 0)))
  push!(vb.assumptions, Set{Int}([idx0]))
  return idx0
end

function _normalize_coeffs_dict(d::AbstractDict{Int, <:Real}, n::Int)
  out = Dict{Int, ExactRational}()
  for (j, v) in d
    (1 <= j <= n) || throw(BoundsError("Variable index $j out of 1:$n"))
    q = _to_exact_rational(v)
    !iszero(q) && (out[j] = q)
  end
  return out
end

function _normalize_coeffs_dict(v::AbstractVector{<:Real}, n::Int)
  length(v) == n || throw(DimensionMismatch("Expected length $n, got $(length(v))"))
  out = Dict{Int, ExactRational}()
  for j = 1:n
    q = _to_exact_rational(v[j])
    !iszero(q) && (out[j] = q)
  end
  return out
end

function _combine_vipr_terms(
  vb::VIPRBuilder,
  sense::Char,
  terms_in::AbstractVector{<:Tuple{Int, Real}},
)
  sense in ('L', 'G', 'E') || throw(ArgumentError("sense must be 'L', 'G', or 'E'"))
  comb_coeffs = Dict{Int, ExactRational}()
  comb_rhs = zero(ExactRational)
  clean_terms = Tuple{Int, ExactRational}[]
  merged_assumps = Set{Int}()

  for (idx0, mult_raw) in terms_in
    lam = _to_exact_rational(mult_raw)
    iszero(lam) && continue
    src = _get_vipr_con(vb, idx0)

    # Check VIPR sign compatibility for target sense
    if sense == 'G'
      (src.sense == 'G' && lam < 0) &&
        throw(ArgumentError("Negative multiplier $lam on 'G' constraint $idx0 for 'G' derivation"))
      (src.sense == 'L' && lam > 0) &&
        throw(ArgumentError("Positive multiplier $lam on 'L' constraint $idx0 for 'G' derivation"))
    elseif sense == 'L'
      (src.sense == 'L' && lam < 0) &&
        throw(ArgumentError("Negative multiplier $lam on 'L' constraint $idx0 for 'L' derivation"))
      (src.sense == 'G' && lam > 0) &&
        throw(ArgumentError("Positive multiplier $lam on 'G' constraint $idx0 for 'L' derivation"))
    else
      src.sense == 'E' ||
        throw(ArgumentError("Cannot use inequality constraint $idx0 in 'E' derivation"))
    end

    for (j, aij) in src.coeffs
      nv = get(comb_coeffs, j, zero(ExactRational)) + lam * aij
      if iszero(nv)
        delete!(comb_coeffs, j)
      else
        comb_coeffs[j] = nv
      end
    end
    comb_rhs += lam * src.rhs
    push!(clean_terms, (idx0, lam))
    union!(merged_assumps, vb.assumptions[idx0 + 1])
  end

  return (comb_coeffs, comb_rhs, clean_terms, merged_assumps)
end

"""
    add_lincomb!(vb::VIPRBuilder, sense::Char, terms; rhs_override = nothing, name = "lin") -> Int

Derive an exact conical combination `{ lin ... }` of existing constraints/bounds/derivations and
return its 0-based VIPR constraint index.
"""
function add_lincomb!(
  vb::VIPRBuilder,
  sense::Char,
  terms_in::AbstractVector{<:Tuple{Int, Real}};
  rhs_override::Union{Nothing, Real} = nothing,
  name::AbstractString = "lin_$(length(vb.derivations) + 1)",
)
  coeffs, rhs_comb, clean_terms, assumps = _combine_vipr_terms(vb, sense, terms_in)
  rhs_final = rhs_override === nothing ? rhs_comb : _to_exact_rational(rhs_override)
  if sense == 'G' && rhs_final > rhs_comb
    throw(ArgumentError("Claimed 'G' RHS $rhs_final exceeds linear combination RHS $rhs_comb"))
  elseif sense == 'L' && rhs_final < rhs_comb
    throw(
      ArgumentError("Claimed 'L' RHS $rhs_final is tighter than linear combination RHS $rhs_comb"),
    )
  elseif sense == 'E' && rhs_final != rhs_comb
    throw(ArgumentError("Claimed 'E' RHS $rhs_final != linear combination RHS $rhs_comb"))
  end

  idx0 = length(vb.base_cons) + length(vb.derivations)
  con = _VIPRCon(replace(String(name), r"\s+" => "_"), sense, rhs_final, coeffs)
  push!(vb.derivations, _VIPRDer(con, :lin, clean_terms, (0, 0, 0, 0)))
  push!(vb.assumptions, assumps)
  return idx0
end

"""
    add_cg_round!(vb::VIPRBuilder, sense::Char, terms; name = "cg") -> Int

Derive a Chvátal-Gomory rounded cut `{ rnd ... }`: verifies in `ℚ` that every continuous variable
coefficient cancels to `0 // 1`, every integer variable coefficient is in `ℤ`, and rounds the RHS
(`ceil` for `'G'`, `floor` for `'L'`), returning the 0-based VIPR index.
"""
function add_cg_round!(
  vb::VIPRBuilder,
  sense::Char,
  terms_in::AbstractVector{<:Tuple{Int, Real}};
  name::AbstractString = "cg_$(length(vb.derivations) + 1)",
)
  sense in ('L', 'G') || throw(ArgumentError("CG rounding requires sense 'L' or 'G'"))
  coeffs, rhs_comb, clean_terms, assumps = _combine_vipr_terms(vb, sense, terms_in)

  is_int = falses(length(vb.em.c))
  for j in vb.em.int_vars
    is_int[j] = true
  end
  for (j, val) in coeffs
    is_int[j] ||
      throw(ArgumentError("Continuous variable $(vb.em.varnames[j]) has nonzero CG coeff $val"))
    denominator(val) == 1 ||
      throw(ArgumentError("Integer variable $(vb.em.varnames[j]) has fractional CG coeff $val"))
  end

  rhs_rnd =
    sense == 'G' ? (ceil(BigInt, rhs_comb) // BigInt(1)) : (floor(BigInt, rhs_comb) // BigInt(1))
  idx0 = length(vb.base_cons) + length(vb.derivations)
  con = _VIPRCon(replace(String(name), r"\s+" => "_"), sense, rhs_rnd, coeffs)
  push!(vb.derivations, _VIPRDer(con, :rnd, clean_terms, (0, 0, 0, 0)))
  push!(vb.assumptions, assumps)
  return idx0
end

function _con_dominates(src::_VIPRCon, target::_VIPRCon)
  # An absurdity (0 >= pos, 0 <= neg, 0 == nonzero) dominates any target constraint!
  if isempty(src.coeffs)
    if (src.sense == 'G' && src.rhs > 0) ||
       (src.sense == 'L' && src.rhs < 0) ||
       (src.sense == 'E' && !iszero(src.rhs))
      return true
    end
  end
  src.coeffs == target.coeffs || return false
  if target.sense == 'G'
    (src.sense == 'G' || src.sense == 'E') || return false
    return src.rhs >= target.rhs
  elseif target.sense == 'L'
    (src.sense == 'L' || src.sense == 'E') || return false
    return src.rhs <= target.rhs
  else
    return src.sense == 'E' && src.rhs == target.rhs
  end
end

function _is_valid_split_pair(em_int_mask::BitVector, c1::_VIPRCon, c2::_VIPRCon)
  # One must be d'x <= k ('L') and the other d'x >= k + 1 ('G') with integer d on int vars and k in Z
  (a_le, k_le, a_ge, k_ge) = if c1.sense == 'L' && c2.sense == 'G'
    (c1.coeffs, c1.rhs, c2.coeffs, c2.rhs)
  elseif c1.sense == 'G' && c2.sense == 'L'
    (c2.coeffs, c2.rhs, c1.coeffs, c1.rhs)
  else
    return false
  end
  a_le == a_ge || return false
  (denominator(k_le) == 1 && denominator(k_ge) == 1 && k_ge == k_le + 1) || return false
  for (j, v) in a_le
    (em_int_mask[j] && denominator(v) == 1) || return false
  end
  return true
end

"""
    add_unsplit!(vb::VIPRBuilder, coeffs_in, sense::Char, rhs::Real, i1::Int, l1::Int, i2::Int, l2::Int; name = "uns") -> Int

Resolve a valid integer disjunction `(l1, l2)` from branch conclusions `(i1, i2)` via `{ uns i1 l1 i2 l2 }`,
discharging `l1` from `A(i1)` and `l2` from `A(i2)`.
"""
function add_unsplit!(
  vb::VIPRBuilder,
  coeffs_in,
  sense::Char,
  rhs_in::Real,
  i1::Int,
  l1::Int,
  i2::Int,
  l2::Int;
  name::AbstractString = "uns_$(length(vb.derivations) + 1)",
)
  nb = length(vb.base_cons)
  for idx in (l1, l2)
    (idx >= nb && vb.derivations[idx - nb + 1].rule == :asm) ||
      throw(ArgumentError("Disjunction index $idx is not an `{ asm }` derivation"))
  end

  int_mask = falses(length(vb.em.c))
  for j in vb.em.int_vars
    int_mask[j] = true
  end
  _is_valid_split_pair(int_mask, _get_vipr_con(vb, l1), _get_vipr_con(vb, l2)) || throw(
    ArgumentError("Assumptions ($l1, $l2) do not form a valid integer split d'x <= k / d'x >= k+1"),
  )

  target_coeffs = _normalize_coeffs_dict(coeffs_in, length(vb.em.c))
  target =
    _VIPRCon(replace(String(name), r"\s+" => "_"), sense, _to_exact_rational(rhs_in), target_coeffs)

  _con_dominates(_get_vipr_con(vb, i1), target) ||
    throw(ArgumentError("Branch conclusion $i1 does not dominate target constraint"))
  _con_dominates(_get_vipr_con(vb, i2), target) ||
    throw(ArgumentError("Branch conclusion $i2 does not dominate target constraint"))

  a1 = setdiff(vb.assumptions[i1 + 1], Set{Int}([l1]))
  a2 = setdiff(vb.assumptions[i2 + 1], Set{Int}([l2]))
  merged = union(a1, a2)

  idx0 = nb + length(vb.derivations)
  push!(vb.derivations, _VIPRDer(target, :uns, Tuple{Int, ExactRational}[], (i1, l1, i2, l2)))
  push!(vb.assumptions, merged)
  return idx0
end

_fmt_vipr_rat(q::ExactRational) =
  denominator(q) == 1 ? string(numerator(q)) : "$(numerator(q))/$(denominator(q))"

function _write_vipr_con_prefix(
  io::IO,
  c::_VIPRCon;
  obj_coeffs::Union{Nothing, Dict{Int, ExactRational}} = nothing,
)
  print(io, c.name, " ", c.sense, " ", _fmt_vipr_rat(c.rhs), " ")
  if obj_coeffs !== nothing && c.coeffs == obj_coeffs
    print(io, "OBJ")
  else
    print(io, length(c.coeffs))
    for j in sort!(collect(keys(c.coeffs)))
      print(io, " ", j - 1, " ", _fmt_vipr_rat(c.coeffs[j]))
    end
  end
end

"""
    write_vipr(io::IO, vb::VIPRBuilder; version::AbstractString = "1.1") -> IO
    write_vipr(path::AbstractString, vb::VIPRBuilder; version::AbstractString = "1.1") -> String

Serialize `vb` to a standard `VIPR 1.1` (or `1.0`) certificate stream or file (`.vipr` / `.vipr.gz`),
emitting `OBJ` shorthand on objective derivations (when `version != "1.0"`) and `RTP infeas` for
infeasibility certificates (matching `viprchk` and Szeider's `vorc`).
"""
function write_vipr(io::IO, vb::VIPRBuilder; version::AbstractString = "1.1")
  em = vb.em
  n = length(em.c)
  obj_dict = Dict{Int, ExactRational}(j => em.c[j] for j = 1:n if !iszero(em.c[j]))
  der_obj_ref = version == "1.0" ? nothing : obj_dict

  println(io, "% VIPR $version certificate generated by ExactMIPVerify.jl for $(em.name)")
  println(io, "% Objective constant offset c0 = $(_fmt_vipr_rat(em.c0))")
  println(io, "VER $version")

  println(io, "VAR $n")
  for j = 1:n
    println(io, replace(em.varnames[j], r"\s+" => "_"))
  end

  println(io, "INT $(length(em.int_vars))")
  for j in sort(em.int_vars)
    println(io, j - 1)
  end

  sense_str = em.objsense == :max ? "max" : "min"
  obj_nz = [(j - 1, em.c[j]) for j = 1:n if !iszero(em.c[j])]
  println(io, "OBJ $sense_str")
  print(io, length(obj_nz))
  for (j0, cj) in obj_nz
    print(io, " ", j0, " ", _fmt_vipr_rat(cj))
  end
  println(io)

  println(io, "CON $(length(vb.base_cons)) $(vb.nbnd)")
  for c in vb.base_cons
    _write_vipr_con_prefix(io, c)
    println(io)
  end

  if vb.rtp_infeasible
    println(io, "RTP infeas")
  else
    lb_s = isfinite(vb.rtp_lb) ? _fmt_vipr_rat(vb.rtp_lb - em.c0) : "-inf"
    ub_s = isfinite(vb.rtp_ub) ? _fmt_vipr_rat(vb.rtp_ub - em.c0) : "inf"
    println(io, "RTP range $lb_s $ub_s")
  end

  println(io, "SOL $(length(vb.solutions))")
  for (sname, xvec) in vb.solutions
    nz_x = [(j - 1, xvec[j]) for j = 1:n if !iszero(xvec[j])]
    print(io, sname, " ", length(nz_x))
    for (j0, xj) in nz_x
      print(io, " ", j0, " ", _fmt_vipr_rat(xj))
    end
    println(io)
  end

  println(io, "DER $(length(vb.derivations))")
  for d in vb.derivations
    _write_vipr_con_prefix(io, d.con; obj_coeffs = der_obj_ref)
    if d.rule == :asm
      println(io, " { asm } -1")
    elseif d.rule == :lin || d.rule == :rnd
      rstr = d.rule == :lin ? "lin" : "rnd"
      print(io, " { ", rstr, " ", length(d.terms))
      for (idx0, mult) in d.terms
        print(io, " ", idx0, " ", _fmt_vipr_rat(mult))
      end
      println(io, " } -1")
    elseif d.rule == :uns
      (i1, l1, i2, l2) = d.uns_args
      println(io, " { uns $i1 $l1 $i2 $l2 } -1")
    end
  end
  return io
end

function write_vipr(path::AbstractString, vb::VIPRBuilder; version::AbstractString = "1.1")
  if endswith(lowercase(path), ".gz")
    open(path, "w") do raw_io
      stream = GzipCompressorStream(raw_io)
      try
        write_vipr(stream, vb; version = version)
      finally
        close(stream)
      end
    end
  else
    open(path, "w") do io
      write_vipr(io, vb; version = version)
    end
  end
  return path
end

"""
    VIPRVerifyReport

Independent verification report produced by the native pure-Julia `verify_vipr` proof checker.
"""
struct VIPRVerifyReport
  is_valid::Bool
  rtp_kind::Symbol # :infeasible or :range
  certified_lb::ExactRational
  certified_ub::ExactRational
  num_vars::Int
  num_cons::Int
  num_ders::Int
  failure_reason::String
end

"""
    verify_vipr(path_or_io) -> VIPRVerifyReport

Independently parse and verify a `VIPR 1.0` certificate (`.vipr` or `.vipr.gz`) in pure Julia
using exact `Rational{BigInt}` arithmetic — checking all `SOL` vectors, `lin` combinations,
`rnd` Chvátal-Gomory steps, `asm` assumptions, `uns` disjunction closures, and final `RTP` claims.
"""
function verify_vipr(path::AbstractString)
  isfile(path) || throw(ArgumentError("VIPR file not found: $path"))
  if endswith(lowercase(path), ".gz")
    return open(path, "r") do raw_io
      stream = GzipDecompressorStream(raw_io)
      try
        verify_vipr(stream)
      finally
        close(stream)
      end
    end
  else
    return open(verify_vipr, path, "r")
  end
end

function verify_vipr(io::IO)
  # Token-stream parser ignoring '%' comment lines
  tokens = String[]
  while !eof(io)
    ln = strip(readline(io))
    (isempty(ln) || startswith(ln, '%')) && continue
    append!(tokens, split(ln))
  end

  pos = Ref(1)
  next_tok() = (t = tokens[pos[]]; pos[] += 1; t)
  next_int() = parse(Int, next_tok())
  function next_vipr_rat()
    t = next_tok()
    low = lowercase(t)
    (low == "inf" || low == "+inf") && return POS_INF
    low == "-inf" && return NEG_INF
    return _parse_exact_token(t)
  end

  try
    ver_kw = next_tok()
    ver_num = next_tok()
    (ver_kw == "VER" && startswith(ver_num, "1.")) || return VIPRVerifyReport(
      false,
      :unknown,
      NEG_INF,
      POS_INF,
      0,
      0,
      0,
      "Expected VER 1.x, got $ver_kw $ver_num",
    )

    next_tok() == "VAR" ||
      return VIPRVerifyReport(false, :unknown, NEG_INF, POS_INF, 0, 0, 0, "Expected VAR")
    nvar = next_int()
    varnames = [next_tok() for _ = 1:nvar]

    next_tok() == "INT" ||
      return VIPRVerifyReport(false, :unknown, NEG_INF, POS_INF, nvar, 0, 0, "Expected INT")
    nint = next_int()
    int_mask = falses(nvar)
    for _ = 1:nint
      j0 = next_int()
      int_mask[j0 + 1] = true
    end

    next_tok() == "OBJ" ||
      return VIPRVerifyReport(false, :unknown, NEG_INF, POS_INF, nvar, 0, 0, "Expected OBJ")
    sense_tok = lowercase(next_tok())
    objsense = sense_tok == "max" ? :max : :min
    obj_nnz = next_int()
    obj_coeffs = Dict{Int, ExactRational}()
    for _ = 1:obj_nnz
      j1 = next_int() + 1
      val = next_vipr_rat()
      !iszero(val) && (obj_coeffs[j1] = val)
    end

    function _read_con_lhs()
      cname = next_tok()
      csense = only(next_tok())
      crhs = next_vipr_rat()
      ntok = next_tok()
      ccoeffs = if ntok == "OBJ"
        copy(obj_coeffs)
      else
        k = parse(Int, ntok)
        d = Dict{Int, ExactRational}()
        for _ = 1:k
          j1 = next_int() + 1
          v = next_vipr_rat()
          !iszero(v) && (d[j1] = v)
        end
        d
      end
      return _VIPRCon(cname, csense, crhs, ccoeffs)
    end

    next_tok() == "CON" ||
      return VIPRVerifyReport(false, :unknown, NEG_INF, POS_INF, nvar, 0, 0, "Expected CON")
    ncon = next_int()
    _nbnd = next_int()
    all_cons = Vector{_VIPRCon}(undef, ncon)
    for i = 1:ncon
      all_cons[i] = _read_con_lhs()
    end

    next_tok() == "RTP" ||
      return VIPRVerifyReport(false, :unknown, NEG_INF, POS_INF, nvar, ncon, 0, "Expected RTP")
    rtp_mode = lowercase(next_tok())
    rtp_kind = (rtp_mode == "infeas" || rtp_mode == "inf") ? :infeasible : :range
    target_lb = NEG_INF
    target_ub = POS_INF
    if rtp_kind == :range
      target_lb = next_vipr_rat()
      target_ub = next_vipr_rat()
    end

    # Optional SOL section
    sols = Vector{Vector{ExactRational}}()
    tok = pos[] <= length(tokens) ? next_tok() : "END"
    if tok == "SOL"
      nsol = next_int()
      for _ = 1:nsol
        _sname = next_tok()
        snnz = next_int()
        x = zeros(ExactRational, nvar)
        for _ = 1:snnz
          j1 = next_int() + 1
          x[j1] = next_vipr_rat()
        end
        # Verify x satisfies integrality and all base CON constraints
        for j = 1:nvar
          if int_mask[j] && denominator(x[j]) != 1
            return VIPRVerifyReport(
              false,
              rtp_kind,
              NEG_INF,
              POS_INF,
              nvar,
              ncon,
              0,
              "SOL violates integrality on $(varnames[j])",
            )
          end
        end
        for c in all_cons
          act = zero(ExactRational)
          for (j, aij) in c.coeffs
            act += aij * x[j]
          end
          ok_c =
            c.sense == 'E' ? (act == c.rhs) : (c.sense == 'L' ? (act <= c.rhs) : (act >= c.rhs))
          ok_c || return VIPRVerifyReport(
            false,
            rtp_kind,
            NEG_INF,
            POS_INF,
            nvar,
            ncon,
            0,
            "SOL violates constraint $(c.name)",
          )
        end
        push!(sols, x)
      end
      tok = pos[] <= length(tokens) ? next_tok() : "END"
    end

    assumps = [Set{Int}() for _ = 1:ncon]
    is_asm_idx = Set{Int}()
    nder = 0

    if tok == "DER"
      nder = next_int()
      for d_iter = 1:nder
        c_der = _read_con_lhs()
        idx0 = length(all_cons)
        next_tok() == "{" || return VIPRVerifyReport(
          false,
          rtp_kind,
          NEG_INF,
          POS_INF,
          nvar,
          ncon,
          nder,
          "Expected '{' in DER $d_iter",
        )
        rule_tok = next_tok()

        if rule_tok == "asm"
          next_tok() == "}" || return VIPRVerifyReport(
            false,
            rtp_kind,
            NEG_INF,
            POS_INF,
            nvar,
            ncon,
            nder,
            "Expected '}' after asm",
          )
          _unref = next_int()
          push!(all_cons, c_der)
          push!(assumps, Set{Int}([idx0]))
          push!(is_asm_idx, idx0)

        elseif rule_tok == "lin" || rule_tok == "rnd"
          nterms = next_int()
          comb = Dict{Int, ExactRational}()
          rhs_c = zero(ExactRational)
          aset = Set{Int}()
          for _ = 1:nterms
            src_i0 = next_int()
            lam = next_vipr_rat()
            iszero(lam) && continue
            src = all_cons[src_i0 + 1]
            if c_der.sense == 'G'
              ((src.sense == 'G' && lam < 0) || (src.sense == 'L' && lam > 0)) &&
                return VIPRVerifyReport(
                  false,
                  rtp_kind,
                  NEG_INF,
                  POS_INF,
                  nvar,
                  ncon,
                  nder,
                  "Sign mismatch in DER $d_iter",
                )
            elseif c_der.sense == 'L'
              ((src.sense == 'L' && lam < 0) || (src.sense == 'G' && lam > 0)) &&
                return VIPRVerifyReport(
                  false,
                  rtp_kind,
                  NEG_INF,
                  POS_INF,
                  nvar,
                  ncon,
                  nder,
                  "Sign mismatch in DER $d_iter",
                )
            else
              src.sense == 'E' || return VIPRVerifyReport(
                false,
                rtp_kind,
                NEG_INF,
                POS_INF,
                nvar,
                ncon,
                nder,
                "Inequality in 'E' DER $d_iter",
              )
            end
            for (j, aij) in src.coeffs
              nv = get(comb, j, zero(ExactRational)) + lam * aij
              iszero(nv) ? delete!(comb, j) : (comb[j] = nv)
            end
            rhs_c += lam * src.rhs
            union!(aset, assumps[src_i0 + 1])
          end
          next_tok() == "}" || return VIPRVerifyReport(
            false,
            rtp_kind,
            NEG_INF,
            POS_INF,
            nvar,
            ncon,
            nder,
            "Expected '}' in DER $d_iter",
          )
          _unref = next_int()

          if rule_tok == "rnd"
            for (j, val) in comb
              (int_mask[j] && denominator(val) == 1) || return VIPRVerifyReport(
                false,
                rtp_kind,
                NEG_INF,
                POS_INF,
                nvar,
                ncon,
                nder,
                "Invalid CG rounding on var $j in DER $d_iter",
              )
            end
            rhs_c =
              c_der.sense == 'G' ? (ceil(BigInt, rhs_c) // BigInt(1)) :
              (floor(BigInt, rhs_c) // BigInt(1))
          end

          tmp_src = _VIPRCon("_comb", c_der.sense, rhs_c, comb)
          _con_dominates(tmp_src, c_der) || return VIPRVerifyReport(
            false,
            rtp_kind,
            NEG_INF,
            POS_INF,
            nvar,
            ncon,
            nder,
            "Derived constraint $(c_der.name) not dominated by $rule_tok",
          )
          push!(all_cons, c_der)
          push!(assumps, aset)

        elseif rule_tok == "uns"
          i1, l1, i2, l2 = next_int(), next_int(), next_int(), next_int()
          next_tok() == "}" || return VIPRVerifyReport(
            false,
            rtp_kind,
            NEG_INF,
            POS_INF,
            nvar,
            ncon,
            nder,
            "Expected '}' after uns",
          )
          _unref = next_int()
          (l1 in is_asm_idx && l2 in is_asm_idx) || return VIPRVerifyReport(
            false,
            rtp_kind,
            NEG_INF,
            POS_INF,
            nvar,
            ncon,
            nder,
            "uns ($l1, $l2) must be asm rows",
          )
          _is_valid_split_pair(int_mask, all_cons[l1 + 1], all_cons[l2 + 1]) ||
            return VIPRVerifyReport(
              false,
              rtp_kind,
              NEG_INF,
              POS_INF,
              nvar,
              ncon,
              nder,
              "Invalid integer disjunction ($l1, $l2)",
            )
          (_con_dominates(all_cons[i1 + 1], c_der) && _con_dominates(all_cons[i2 + 1], c_der)) ||
            return VIPRVerifyReport(
              false,
              rtp_kind,
              NEG_INF,
              POS_INF,
              nvar,
              ncon,
              nder,
              "uns branches do not dominate $(c_der.name)",
            )
          aset = union(
            setdiff(assumps[i1 + 1], Set{Int}([l1])),
            setdiff(assumps[i2 + 1], Set{Int}([l2])),
          )
          push!(all_cons, c_der)
          push!(assumps, aset)
        else
          return VIPRVerifyReport(
            false,
            rtp_kind,
            NEG_INF,
            POS_INF,
            nvar,
            ncon,
            nder,
            "Unknown DER rule $rule_tok",
          )
        end
      end
    end

    # Verify final RTP claim against assumption-free constraints and SOL vectors
    absurd_target = _VIPRCon("_absurd", 'G', one(ExactRational), Dict{Int, ExactRational}())
    if rtp_kind == :infeasible
      proved_inf = any(
        k -> isempty(assumps[k]) && _con_dominates(all_cons[k], absurd_target),
        1:length(all_cons),
      )
      return proved_inf ?
             VIPRVerifyReport(true, :infeasible, POS_INF, NEG_INF, nvar, ncon, nder, "") :
             VIPRVerifyReport(
        false,
        :infeasible,
        NEG_INF,
        POS_INF,
        nvar,
        ncon,
        nder,
        "No assumption-free absurdity derived",
      )
    else
      # Check primal bound from SOL if required
      if objsense == :min && isfinite(target_ub)
        ok_p = any(sols) do x
          val = sum((cj * x[j] for (j, cj) in obj_coeffs); init = zero(ExactRational))
          val <= target_ub
        end
        ok_p || return VIPRVerifyReport(
          false,
          :range,
          NEG_INF,
          POS_INF,
          nvar,
          ncon,
          nder,
          "No SOL certifies upper bound $target_ub",
        )
      elseif objsense == :max && isfinite(target_lb)
        ok_p = any(sols) do x
          val = sum((cj * x[j] for (j, cj) in obj_coeffs); init = zero(ExactRational))
          val >= target_lb
        end
        ok_p || return VIPRVerifyReport(
          false,
          :range,
          NEG_INF,
          POS_INF,
          nvar,
          ncon,
          nder,
          "No SOL certifies lower bound $target_lb",
        )
      end

      # Check dual bound from assumption-free derived constraints if required
      if objsense == :min && isfinite(target_lb)
        goal_con = _VIPRCon("_goal_lb", 'G', target_lb, obj_coeffs)
        ok_d =
          any(k -> isempty(assumps[k]) && _con_dominates(all_cons[k], goal_con), 1:length(all_cons))
        ok_d || return VIPRVerifyReport(
          false,
          :range,
          NEG_INF,
          POS_INF,
          nvar,
          ncon,
          nder,
          "No assumption-free derivation certifies lower bound $target_lb",
        )
      elseif objsense == :max && isfinite(target_ub)
        goal_con = _VIPRCon("_goal_ub", 'L', target_ub, obj_coeffs)
        ok_d =
          any(k -> isempty(assumps[k]) && _con_dominates(all_cons[k], goal_con), 1:length(all_cons))
        ok_d || return VIPRVerifyReport(
          false,
          :range,
          NEG_INF,
          POS_INF,
          nvar,
          ncon,
          nder,
          "No assumption-free derivation certifies upper bound $target_ub",
        )
      end

      return VIPRVerifyReport(true, :range, target_lb, target_ub, nvar, ncon, nder, "")
    end
  catch err
    return VIPRVerifyReport(false, :unknown, NEG_INF, POS_INF, 0, 0, 0, sprint(showerror, err))
  end
end
