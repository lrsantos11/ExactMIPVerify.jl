module ExactMIPVerify

using CodecZlib
using Downloads
using HiGHS
using IntervalArithmetic
using JSON3
using JuMP
using LinearAlgebra
using MathOptInterface
using QPSReader
using SHA
using Scratch
using SparseArrays

const MOI = MathOptInterface
const ExactRational = Rational{BigInt}
const POS_INF = BigInt(1) // BigInt(0)
const NEG_INF = BigInt(-1) // BigInt(0)

# Extension hook for exact dense linear system solves (overridden by ExactMIPVerifyNemoExt when Nemo is loaded)
abstract type AbstractExactLinearBackend end
struct PureJuliaBackend <: AbstractExactLinearBackend end

const _ACTIVE_LINEAR_BACKEND = Ref{AbstractExactLinearBackend}(PureJuliaBackend())

active_linear_backend() = _ACTIVE_LINEAR_BACKEND[]
function _set_linear_backend!(b::AbstractExactLinearBackend)
  _ACTIVE_LINEAR_BACKEND[] = b
  return b
end

function _solve_dense_exact(
  ::PureJuliaBackend,
  B::Matrix{ExactRational},
  rhs::Vector{ExactRational},
)
  isempty(rhs) && return ExactRational[]
  F = lu(B; check = true)
  return F \ rhs
end

"""
    solve_exact_linear_system(B::AbstractMatrix{Rational{BigInt}}, rhs::AbstractVector{Rational{BigInt}})

Solve the square nonsingular rational system `B * x = rhs` over `ℚ` with zero rounding error.
Performs Tarjan/Dulmage-Mendelsohn row- and column-singleton peeling ("bump-and-spike" reduction)
in `O(nnz(B))` before factoring only the remaining dense core via `active_linear_backend()`.
"""
function solve_exact_linear_system(
  B::AbstractMatrix{ExactRational},
  rhs::AbstractVector{ExactRational};
  max_core_dim::Union{Nothing, Int} = nothing,
)
  k = size(B, 1)
  size(B, 2) == k || throw(DimensionMismatch("Basis matrix B must be square, got $(size(B))"))
  length(rhs) == k || throw(DimensionMismatch("rhs length $(length(rhs)) != $k"))
  k == 0 && return ExactRational[]

  S = B isa SparseMatrixCSC ? B : sparse(B)
  ST = sparse(transpose(S))

  row_active = trues(k)
  col_active = trues(k)
  row_deg = zeros(Int, k)
  col_deg = zeros(Int, k)

  for j = 1:k
    col_deg[j] = length(nzrange(S, j))
    for p in nzrange(S, j)
      row_deg[S.rowval[p]] += 1
    end
  end

  row_q = Int[i for i = 1:k if row_deg[i] == 1]
  col_q = Int[j for j = 1:k if col_deg[j] == 1]

  x = zeros(ExactRational, k)
  rhs_work = Vector{ExactRational}(rhs)
  post_stack = Tuple{Int, Int}[]

  while !isempty(row_q) || !isempty(col_q)
    while !isempty(row_q)
      i = pop!(row_q)
      row_active[i] || continue
      row_deg[i] == 0 && throw(SingularException(i))
      row_deg[i] == 1 || continue

      # Find unique active column j in row i
      j_piv = 0
      piv_val = zero(ExactRational)
      for p in nzrange(ST, i)
        j = ST.rowval[p]
        if col_active[j]
          j_piv = j
          piv_val = ST.nzval[p]
          break
        end
      end
      (j_piv == 0 || iszero(piv_val)) && throw(SingularException(i))

      xj = rhs_work[i] / piv_val
      x[j_piv] = xj
      row_active[i] = false
      col_active[j_piv] = false

      for p in nzrange(S, j_piv)
        i2 = S.rowval[p]
        if row_active[i2]
          rhs_work[i2] -= S.nzval[p] * xj
          row_deg[i2] -= 1
          row_deg[i2] == 1 && push!(row_q, i2)
        end
      end
    end

    while !isempty(col_q)
      j = pop!(col_q)
      col_active[j] || continue
      col_deg[j] == 0 && throw(SingularException(j))
      col_deg[j] == 1 || continue

      # Find unique active row i containing column j
      i_piv = 0
      for p in nzrange(S, j)
        i = S.rowval[p]
        if row_active[i]
          i_piv = i
          break
        end
      end
      i_piv == 0 && throw(SingularException(j))

      push!(post_stack, (i_piv, j))
      row_active[i_piv] = false
      col_active[j] = false

      for p in nzrange(ST, i_piv)
        j2 = ST.rowval[p]
        if col_active[j2]
          col_deg[j2] -= 1
          col_deg[j2] == 1 && push!(col_q, j2)
        end
      end
      # Break back to row_q check whenever new singletons appear
      !isempty(row_q) && break
    end
  end

  rem_rows = findall(row_active)
  rem_cols = findall(col_active)
  length(rem_rows) == length(rem_cols) || throw(SingularException(1))

  if !isempty(rem_rows)
    if max_core_dim !== nothing &&
       length(rem_rows) > max_core_dim &&
       active_linear_backend() isa PureJuliaBackend
      throw(
        ArgumentError(
          "Dense basis core dimension $(length(rem_rows)) exceeds max_core_dim=$max_core_dim without Nemo loaded",
        ),
      )
    end
    B_core = Matrix{ExactRational}(S[rem_rows, rem_cols])
    rhs_core = rhs_work[rem_rows]
    x_core = _solve_dense_exact(active_linear_backend(), B_core, rhs_core)
    for (idx, j) in enumerate(rem_cols)
      x[j] = x_core[idx]
    end
  end

  # Backward substitution for postponed column-singleton pairs
  for idx = length(post_stack):-1:1
    (i, j_piv) = post_stack[idx]
    acc = ExactRational(rhs[i])
    piv_val = zero(ExactRational)
    for p in nzrange(ST, i)
      j2 = ST.rowval[p]
      if j2 == j_piv
        piv_val = ST.nzval[p]
      else
        acc -= ST.nzval[p] * x[j2]
      end
    end
    iszero(piv_val) && throw(SingularException(j_piv))
    x[j_piv] = acc / piv_val
  end

  return x
end

include("model.jl")
include("cache.jl")
include("solutions.jl")
include("primal.jl")
include("neumaier_shcherbina.jl")
include("vipr.jl")
include("vorc.jl")
include("llm4mip.jl")

export ExactRational,
  POS_INF,
  NEG_INF,
  IndicatorRow,
  ExactModel,
  load_exact_model,
  to_jump_exact,
  neumaier_shcherbina_mip,
  miplib_cache_dir,
  fetch_miplib_mps,
  fetch_miplib_sol,
  ParsedSolution,
  read_solution,
  write_exact_solution,
  PrimalAuditReport,
  RationalizeReport,
  UnboundedRayReport,
  audit_primal,
  rationalize_primal,
  verify_unbounded_ray,
  SafeBoundReport,
  InfeasibilityCertReport,
  MIRCut,
  GeneralizedGomoryCut,
  safe_objective_bound,
  propagate_exact_bounds,
  compute_safe_lp_bound,
  safe_infeasibility_certificate,
  certify_lp_infeasibility,
  mir_rounding_lemma,
  safe_aggregate_row,
  safe_mir_pair_cut,
  safe_generalized_gomory_cut,
  certify_optimality,
  VIPRBuilder,
  VIPRVerifyReport,
  add_lincomb!,
  add_cg_round!,
  add_assumption!,
  add_unsplit!,
  set_vipr_bound_target!,
  set_vipr_infeasible_target!,
  add_vipr_solution!,
  write_vipr,
  verify_vipr,
  VORC_CASCADE_DENOMS,
  VORCStats,
  VORCResult,
  continued_fraction_rational,
  vorc_derive_bound,
  vorc_derive_farkas,
  vorc_propagate_bounds!,
  vorc_generate_root_cuts!,
  synthesize_vipr,
  InstanceCampaignAudit,
  audit_campaign_instance,
  anonymize_mps_exact,
  unanonymize_solution,
  solve_exact_linear_system

end # module ExactMIPVerify
