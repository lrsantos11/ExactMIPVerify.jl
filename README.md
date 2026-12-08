# ExactMIPVerify.jl

Exact rational verification, postprocessing basis rationalization, **Neumaier–Shcherbina (2004)** safe bounding & cutting-plane certification, and **VIPR 1.0** proof generation/checking for Mixed-Integer Linear Programming (MILP) in Julia.

Built on top of parametric `QPSData{Rational{BigInt}}` in [`QPSReader.jl`](https://github.com/JuliaSmoothOptimizers/QPSReader.jl) ([PR #67](https://github.com/JuliaSmoothOptimizers/QPSReader.jl/pull/67) & [PR #68](https://github.com/JuliaSmoothOptimizers/QPSReader.jl/pull/68)) and [`JuMP.jl`](https://github.com/jump-dev/JuMP.jl) (`GenericModel{Rational{BigInt}}`), `ExactMIPVerify.jl` serves as the mathematical certification layer for the **LLM4MIP** project.

## Installation & Quick Start

Until upstream `QPSReader.jl` PRs #67 and #68 are tagged in a release, add the `llm4mip-dev` branch of `QPSReader.jl` (configured automatically via `[sources]` on Julia 1.11+):

```julia
using Pkg
Pkg.add(url = "https://github.com/lrsantos11/QPSReader.jl", rev = "llm4mip-dev")
Pkg.add(url = "https://github.com/lrsantos11/ExactMIPVerify.jl")
```

```julia
using ExactMIPVerify

# Fetch a MIPLIB 2017 model on demand into Scratch.jl (outside Git/Drive) and load over Q
em = load_exact_model(fetch_miplib_mps("fhnw-schedule-paira100"))
sol = read_solution(em, fetch_miplib_sol("fhnw-schedule-paira100"))

# Rationalize continuous variables via HiGHS simplex basis + exact Q solve -> 0 // 1 violation
rat = rationalize_primal(em, sol.x)
@assert rat.audit.is_exact_feasible

# Certify a global root LP dual bound via Neumaier & Shcherbina (2004) + exact FBBT
bnd = compute_safe_lp_bound(em)
```

## Features

- **Exact Decimal `.mps` / `.mps.gz` Ingestion over $\mathbb{Q}$:** Streams compressed MIPLIB 2017 models directly into raw, unpresolved `Rational{BigInt}` sparse matrices (separating unconditional linear rows from conditional `INDICATORS` rows) with zero IEEE-754 `Float64` contamination, plus lossless `to_jump_exact` conversion to `JuMP.GenericModel{Rational{BigInt}}`.
- **Primal Auditing, Basis Rationalization & Unbounded Rays:**
  - `audit_primal`: Exact rational max-norm auditing of integrality, box bounds, linear rows, and indicator constraints across MIPLIB `=obj=`, Gurobi/COPT `.sol`/`.mst`, CPLEX XML, and JSON solution files.
  - `rationalize_primal`: Projects approximate floating-point solutions onto zero-violation (`0 // 1`) rational points $x^\star \in \mathbb{Z}^{|\mathcal{I}|} \times \mathbb{Q}^{|\mathcal{C}|}$ via optimal LP basis extraction and Tarjan singleton-peeling rational linear solves (with optional `Nemo.jl` FLINT/GMP acceleration via package extension).
  - `verify_unbounded_ray`: Certifies mixed-integer improving rays $(x^\star, d^\star)$ for discrete steps $\alpha \in \mathbb{Z}_+$.
- **Complete Neumaier & Shcherbina (*Math. Program.*, 99:283–296, 2004) Safety Suite:**
  - *Section 2:* Built-in generator `neumaier_shcherbina_mip(n = 20, s = 6)` for the classic ill-conditioned 20-variable pure-integer benchmark where floating-point MILP solvers falsely report infeasibility.
  - *Section 3:* `safe_objective_bound` & `compute_safe_lp_bound` (in both exact $\mathbb{Q}$ and outward-rounded `IntervalArithmetic` modes, with exact dual basis rationalization for unbounded variables).
  - *Section 4:* `safe_infeasibility_certificate` & `certify_lp_infeasibility` ($d(u) > 0$ Farkas certificates and borderline valid cuts, supporting objective-branching cutoffs).
  - *Sections 6–7:* `mir_rounding_lemma` (Lemma 6.1), `safe_aggregate_row`, and `safe_mir_pair_cut`.
  - *Section 8:* `safe_generalized_gomory_cut` (residual-compensated traditional and Ceria–Cornuéjols–Dawande generalized Gomory cuts).
- **VIPR 1.0 / 1.1 Proof Authoring, Pure-Julia Checker & Stefan Szeider (CP 2026) `VORC` Black-Box Proof Synthesizer:**
  - `VIPRBuilder` DSL (`lin`, `rnd`, `asm`, `uns`, `SOL`, `RTP range`/`infeas`, `OBJ` shorthand) and standalone `verify_vipr` exact rational proof checker compatible with `scipopt/vipr`.
  - `synthesize_vipr`: Complete Julia implementation of Stefan Szeider (*CP 2026*, `vorc`) oracle-guided `VIPR 1.1` certificate construction from black-box solvers (`HiGHS`, `Gurobi`, `COPT`), featuring 13-level cascaded continued-fraction rationalization (`10^6..10^18`), free-variable constraint elimination, node-effective LHS repair, certified root bound propagation, DFS with assumption-set backjumping, Best-First B&B, reliability/strong branching, and automatic mixed-integer `SOL` basis rationalization via `rationalize_primal`.
- **LLM4MIP Campaign Utilities:** On-demand `Scratch.jl` MIPLIB fetcher (`fetch_miplib_mps`), Table 6 baseline/incumbent anomaly detector (`audit_campaign_instance`), and precision-preserving instance anonymizer (`anonymize_mps_exact`).

## LP Oracles (`HiGHS.jl` & Pure-Julia `Tulip.jl`) and Optional `Nemo.jl` Acceleration

- **Default Simplex Oracle (`HiGHS.jl`):** All LP postprocessing routines (`compute_safe_lp_bound`, `rationalize_primal`, `certify_lp_infeasibility`, `audit_campaign_instance`) default to `HiGHS.Optimizer`, which provides fast simplex crossover and `MOI.VariableBasisStatus` / `MOI.ConstraintBasisStatus` extraction for exact rational basis solves $B x_B^\star = b_B$ and $B^\top u_B^\star = c_B$.
- **Arbitrary-Precision Pure-Julia Interior-Point Oracle (`Tulip.jl`):** `compute_safe_lp_bound` constructs `JuMP.GenericModel{T}(lp_optimizer)` directly from the exact `Rational{BigInt}` matrices via `lp_scalar_type::Type{T}`. Passing `lp_optimizer = Tulip.Optimizer{BigFloat}, lp_scalar_type = BigFloat` solves ill-conditioned LPs in pure-Julia multi-precision arithmetic (shrinking dual residuals $\|c - A^\top u\|_\infty$ to $\sim 10^{-70}$) before certifying the exact bound over $\mathbb{Q}$.
- **Optional FLINT/GMP Acceleration (`Nemo.jl`):** `Nemo.jl` is configured as a Julia `[weakdeps]` package extension (`ExactMIPVerifyNemoExt`) and is **not** installed by default. Loading `using Nemo` alongside `using ExactMIPVerify` automatically switches dense basis core factorizations to FLINT `QQMatrix`.
