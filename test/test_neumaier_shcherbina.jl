@testset "Neumaier & Shcherbina (2004) Benchmark & Safety Suite" begin
  @testset "Section 2: Pathological 20-variable pure-integer MIP (n=20, s=6)" begin
    ns20 = neumaier_shcherbina_mip(; n = 20, s = 6)
    @test length(ns20.c) == 20
    @test length(ns20.int_vars) == 20
    @test isempty(ns20.cont_vars)

    # Unique feasible integer vertex x* = (1, 2, 1, 2, ..., 1, 2)
    x_star = ExactRational[isodd(j) ? 1 // 1 : 2 // 1 for j = 1:20]
    rep = audit_primal(ns20, x_star)
    @test rep.is_exact_feasible
    @test rep.max_violation == 0 // 1
    @test rep.obj_exact == -2 // 1

    # Verify all 20 inequalities hold with exact equality at x*
    residuals = ns20.A * x_star .- ns20.lcon
    @test all(iszero, residuals)

    # Lossless JuMP GenericModel{Rational{BigInt}} bridge + JuMP.primal_feasibility_report
    jm = to_jump_exact(ns20)
    vars = all_variables(jm)
    pt = Dict(vars[j] => x_star[j] for j = 1:20)
    jmp_rep = primal_feasibility_report(jm, pt; atol = ExactRational(0))
    @test isempty(jmp_rep)

    # Slight float perturbation rationalizes back to exact (1, 2, ..., 1, 2)
    x_noisy = [Float64(x_star[j]) + 1e-4 * (-1)^j for j = 1:20]
    rat_rep = rationalize_primal(ns20, x_noisy)
    @test rat_rep.audit.is_exact_feasible
    @test rat_rep.x_exact == x_star
  end

  @testset "Section 3: Safe LP objective bounds (exact Q and IntervalArithmetic)" begin
    ns20 = neumaier_shcherbina_mip(; n = 20, s = 6)
    bnd = compute_safe_lp_bound(ns20)
    @test bnd.is_valid
    # Minimization problem: safe LP lower bound must never exceed true integer optimum -2//1!
    @test bnd.bound_exact <= -2 // 1
    @test bnd.bound_float <= -2.0 + 1e-12
    @test IntervalArithmetic.inf(bnd.interval_enclosure) <= Float64(bnd.bound_exact)

    # Perturb dual multipliers deliberately and verify safe_objective_bound remains a valid lower bound <= -2//1
    u_perturbed = fill(1 // 10, 20)
    bnd_pert = safe_objective_bound(ns20, u_perturbed)
    @test bnd_pert.is_valid
    @test bnd_pert.bound_exact <= -2 // 1

    bnd_iv = safe_objective_bound(ns20, u_perturbed; mode = :interval)
    @test bnd_iv.is_valid
    @test bnd_iv.bound_float <= Float64(bnd_pert.bound_exact)

    # Unbounded variable dual basis rationalization test:
    # min x1 + 2 x2 s.t. x1 + x2 == 5, x2 >= 1 (x1 free/unbounded!) => optimal LP bound = 6
    mps_free = """
NAME FreeDualTest
ROWS
 N OBJ
 E c1
COLUMNS
 x1 OBJ 1.0 c1 1.0
 x2 OBJ 2.0 c1 1.0
RHS
 rhs c1 5.0
BOUNDS
 FR bnd x1
 LO bnd x2 1.0
ENDATA
"""
    em_free = with_logger(Logging.NullLogger()) do
      load_exact_model(IOBuffer(mps_free))
    end
    bnd_free = compute_safe_lp_bound(em_free; rationalize_dual_basis = true)
    @test bnd_free.is_valid
    # Note x1 = 5 - x2 => x1 + 2 x2 = 5 + x2 >= 6
    @test bnd_free.bound_exact == 6 // 1

    # Exact rational FBBT (Remark 1, p. 288): missing upper bounds implied by x1 + 2 x2 <= 10, x >= 0
    mps_fbbt = """
NAME FBBTTest
ROWS
 N OBJ
 L c1
 G c2
COLUMNS
 x1 OBJ 1.0 c1 1.0
 x1 c2 1.0
 x2 OBJ 3.0 c1 2.0
 x2 c2 1.0
RHS
 rhs c1 10.0
 rhs c2 4.0
ENDATA
"""
    em_fbbt = with_logger(Logging.NullLogger()) do
      load_exact_model(IOBuffer(mps_fbbt))
    end
    Lf, Uf = propagate_exact_bounds(em_fbbt)
    @test Lf == ExactRational[0 // 1, 0 // 1]
    @test Uf == ExactRational[10 // 1, 5 // 1]
    # Even with perturbed dual multiplier u = [-1//100, 1//1] creating negative reduced cost on x1/x2,
    # propagated bounds [0, 10] x [0, 5] certify a finite lower bound without basis rationalization!
    bnd_fbbt = compute_safe_lp_bound(em_fbbt; rationalize_dual_basis = false)
    @test bnd_fbbt.is_valid
    @test bnd_fbbt.bound_exact == 4 // 1
  end

  @testset "Section 4: Safe Farkas certificates of infeasibility & objective branching" begin
    # LP-infeasible system: x1 + x2 >= 5 with 0 <= x1, x2 <= 2
    mps_inf = """
NAME InfeasTest
ROWS
 N OBJ
 G c1
COLUMNS
 x1 OBJ 1.0 c1 1.0
 x2 OBJ 1.0 c1 1.0
RHS
 rhs c1 5.0
BOUNDS
 UP bnd x1 2.0
 UP bnd x2 2.0
ENDATA
"""
    em_inf = with_logger(Logging.NullLogger()) do
      load_exact_model(IOBuffer(mps_inf))
    end
    cert = certify_lp_infeasibility(em_inf)
    @test cert.is_certified_infeasible
    @test cert.farkas_margin > 0 // 1

    # Objective branching cutoff: min x1 + x2 s.t. x1 + x2 >= 3, 0 <= x1, x2 <= 5 with cutoff <= 2
    mps_feas = """
NAME BranchCutoffTest
ROWS
 N OBJ
 G c1
COLUMNS
 x1 OBJ 1.0 c1 1.0
 x2 OBJ 1.0 c1 1.0
RHS
 rhs c1 3.0
BOUNDS
 UP bnd x1 5.0
 UP bnd x2 5.0
ENDATA
"""
    em_feas = with_logger(Logging.NullLogger()) do
      load_exact_model(IOBuffer(mps_feas))
    end
    cert_feas = certify_lp_infeasibility(em_feas)
    @test !cert_feas.is_certified_infeasible
    cert_cut = certify_lp_infeasibility(em_feas; obj_cutoff = 2)
    @test cert_cut.is_certified_infeasible
    @test cert_cut.farkas_margin > 0 // 1
  end

  @testset "Sections 6, 7 & 8: Rounding Lemma 6.1, Safe Aggregation, MIR, and Generalized Gomory" begin
    # Lemma 6.1 exhaustive check over non-negative integer grid 0 <= z1, z2, z3 <= 6
    a = ExactRational[7 // 3, -5 // 4, 11 // 6]
    alpha = ExactRational(13 // 5)
    s = ExactRational(3 // 2)
    b, beta = mir_rounding_lemma(a, alpha, s)
    for z1 = 0:6, z2 = 0:6, z3 = 0:6
      z = ExactRational[z1, z2, z3]
      @test abs(dot(a, z) - alpha) >= dot(b, z) + beta
    end

    # Safe aggregation with perturbed approximate row a_approx
    ns20 = neumaier_shcherbina_mip(; n = 20, s = 6)
    x_star = ExactRational[isodd(j) ? 1 // 1 : 2 // 1 for j = 1:20]
    w = fill(-1 // 5, 20) # negative selects lcon (>= rows)
    a_exact, rhs_exact = safe_aggregate_row(ns20, w)
    @test dot(a_exact, x_star) <= rhs_exact

    a_noisy = [a_exact[j] + (1 // 10_000) * (-1)^j for j = 1:20]
    a_corr, rhs_corr = safe_aggregate_row(ns20, w; a_approx = a_noisy)
    @test dot(a_corr, x_star) <= rhs_corr

    # Safe MIR pair cut: continuous x <= 7/3 z + 1/2 and x <= 4 (a2 = 0, eps2 = 4) for z in Z_+
    # Using Eq. (23) automatic trial scale selection at fractional LP vertex z* = 3/2:
    mir = safe_mir_pair_cut([1 // 1], [7 // 3], 1 // 2, [0 // 1], 4 // 1; z_star = [3 // 2])
    @test mir.scale_s == 7 // 3
    # Fractional LP vertex z* = 3/2, x* = 4 must be strictly cut off, while all integer z >= 0 remain valid!
    @test 4 // 1 > mir.d[1] * (3 // 2) + mir.delta
    for z_int = 0:10
      max_x = min((7 // 3) * z_int + (1 // 2), 4 // 1)
      @test max_x <= mir.d[1] * z_int + mir.delta
    end

    # Section 8: Generalized Gomory cut from active inequalities A x + B z >= d
    # Active system: x + 2 z >= 5, -x + 2 z >= 1 => at vertex x* = 2, z* = 3/2 (4 z >= 6 => z >= 3/2)
    # Exact multiplier y = [1/4, 1/4] gives y'A = [0], y'B = [1] (integral a = [1]), alpha = y'd = 3/2
    A_act = reshape(ExactRational[1, -1], 2, 1)
    B_act = reshape(ExactRational[2, 2], 2, 1)
    d_act = ExactRational[5, 1]
    gg_exact = safe_generalized_gomory_cut(A_act, B_act, d_act, [1 // 4, 1 // 4], [1])
    @test gg_exact.Delta == 0 // 1
    # Cuts off fractional LP vertex (x* = 2, z* = 3/2):
    @test dot(gg_exact.cut_x, [2 // 1]) + dot(gg_exact.cut_z, [3 // 2]) > gg_exact.cut_rhs
    # Preserves every feasible integer solution (e.g. x = 2, z = 2 and x = 1, z = 2):
    for (xv, zv) in ((2 // 1, 2 // 1), (1 // 1, 2 // 1), (3 // 1, 2 // 1), (2 // 1, 3 // 1))
      if xv + 2 * zv >= 5 && -xv + 2 * zv >= 1
        @test dot(gg_exact.cut_x, [xv]) + dot(gg_exact.cut_z, [zv]) <= gg_exact.cut_rhs
      end
    end

    # Noisy multiplier y_noisy = [0.250001, 0.249999] compensated over box x in [0, 10], z in [0, 10]
    gg_noisy = safe_generalized_gomory_cut(
      A_act,
      B_act,
      d_act,
      ["0.250001", "0.249999"],
      [1];
      x_lo = [0],
      x_hi = [10],
      z_lo = [0],
      z_hi = [10],
    )
    @test gg_noisy.Delta > 0 // 1
    @test dot(gg_noisy.cut_x, [2 // 1]) + dot(gg_noisy.cut_z, [3 // 2]) > gg_noisy.cut_rhs
    @test dot(gg_noisy.cut_x, [2 // 1]) + dot(gg_noisy.cut_z, [2 // 1]) <= gg_noisy.cut_rhs
  end
end
