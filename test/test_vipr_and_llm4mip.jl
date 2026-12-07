@testset "VIPR 1.0 Proof Certificates & LLM4MIP Campaign Tools" begin
  @testset "VIPR 1.0 optimality proof (CG cut + integer disjunction unsplitting + SOL)" begin
    # Classic fractional triangle IP:
    # min -x1 - x2
    # s.t. 2 x1 + 2 x2 <= 3   (c1)
    #      0 <= x1, x2 <= 1,  x1, x2 in Z
    # LP optimum is (3/4, 3/4) with value -3/2, while integer optimum is 1 (value -1)!
    # CG cut: 1/2 * (2 x1 + 2 x2 <= 3) => x1 + x2 <= floor(3/2) = 1 => -x1 - x2 >= -1!
    mps_cg = """
NAME          CGTriangle
ROWS
 N  OBJ
 L  c1
COLUMNS
    MARK0     'MARKER'  'INTORG'
    x1        OBJ               -1.0    c1                 2.0
    x2        OBJ               -1.0    c1                 2.0
    MARK1     'MARKER'  'INTEND'
RHS
    rhs       c1                 3.0
BOUNDS
 BV bnd       x1
 BV bnd       x2
ENDATA
"""
    em = with_logger(Logging.NullLogger()) do
      load_exact_model(IOBuffer(mps_cg))
    end

    vb = VIPRBuilder(em)
    set_vipr_bound_target!(vb; lb = -1, ub = -1)
    add_vipr_solution!(vb, "opt_sol", [1 // 1, 0 // 1])

    c1_idx = vb.lin_row_to_vipr[(1, 'L')]
    # Derive x1 + x2 <= 1 via CG rounding (multiplier 1//2 on 2 x1 + 2 x2 <= 3)
    cg_idx = add_cg_round!(vb, 'L', [(c1_idx, 1 // 2)]; name = "cg_cut")
    # Negate x1 + x2 <= 1 (multiplier -1) to derive -x1 - x2 >= -1 (matching OBJ >= -1!)
    add_lincomb!(vb, 'G', [(cg_idx, -1 // 1)]; name = "obj_lb")

    mktempdir() do tmp
      vpath = joinpath(tmp, "triangle.vipr.gz")
      write_vipr(vpath, vb)
      vrep = verify_vipr(vpath)
      @test vrep.is_valid
      @test vrep.rtp_kind == :range
      @test vrep.certified_lb == -1 // 1
      @test vrep.certified_ub == -1 // 1
    end

    # Also test branch-and-bound disjunction (`asm` + `uns`) proving RTP inf on 2 x1 == 1, x1 in {0, 1}!
    mps_inf_ip = """
NAME          OddEvenInf
ROWS
 N  OBJ
 E  c1
COLUMNS
    x1        OBJ                1.0    c1                 2.0
RHS
    rhs       c1                 1.0
BOUNDS
 BV bnd       x1
ENDATA
"""
    em_inf = with_logger(Logging.NullLogger()) do
      load_exact_model(IOBuffer(mps_inf_ip))
    end
    vb_inf = VIPRBuilder(em_inf)
    set_vipr_infeasible_target!(vb_inf)
    eq_idx = vb_inf.lin_row_to_vipr[(1, 'E')]

    # Branch 1: x1 <= 0 (`asm`) => combine 2 x1 == 1 (+1) and x1 <= 0 (-2 in 'G') => 0 >= 1!
    l1 = add_assumption!(vb_inf, Dict(1 => 1), 'L', 0; name = "branch_x1_le_0")
    i1 = add_lincomb!(vb_inf, 'G', [(eq_idx, 1), (l1, -2)]; name = "absurd_b1")

    # Branch 2: x1 >= 1 (`asm`) => combine 2 x1 == 1 (-1) and x1 >= 1 (+2 in 'G') => 0 >= 1!
    l2 = add_assumption!(vb_inf, Dict(1 => 1), 'G', 1; name = "branch_x1_ge_1")
    i2 = add_lincomb!(vb_inf, 'G', [(eq_idx, -1), (l2, 2)]; name = "absurd_b2")

    # Unsplit (i1, l1, i2, l2) => assumption-free absurdity 0 >= 1!
    add_unsplit!(vb_inf, Dict{Int, ExactRational}(), 'G', 1, i1, l1, i2, l2; name = "root_absurd")

    mktempdir() do tmp
      ipath = joinpath(tmp, "infeas.vipr")
      write_vipr(ipath, vb_inf)
      irep = verify_vipr(ipath)
      @test irep.is_valid
      @test irep.rtp_kind == :infeasible
    end
  end

  @testset "Campaign Auditor (Table 6 anomaly detection) & Exact Anonymizer" begin
    ns20 = neumaier_shcherbina_mip(; n = 20, s = 6)
    x_true = ExactRational[isodd(j) ? 1 // 1 : 2 // 1 for j = 1:20]
    x_bogus_miplib = zeros(ExactRational, 20) # infeasible point with "better" bogus objective 0 vs -2, or [0..0, 5] -> obj -5!
    x_bogus_miplib[20] = 5 // 1

    # Simulate both anomalies from Table 6:
    # 1. Invalid MIPLIB v36 incumbent (x_bogus_miplib violates constraints, objective -5 < -2)
    # 2. Spurious floating-point solver baseline dual (-1 > true primal -2!)
    audit = audit_campaign_instance(
      ns20;
      miplib_sol = x_bogus_miplib,
      llm4mip_sol = x_true,
      copt_baseline_dual = -1,
    )
    @test audit.llm4mip_rationalized_feasible == true
    @test audit.llm4mip_obj_exact == -2 // 1
    @test audit.miplib_sol_exact_feasible == false
    @test audit.copt_baseline_dual_contradicts_primal == true
    @test "MIPLIB_V36_INCUMBENT_INFEASIBLE" in audit.anomaly_flags
    @test "SPURIOUS_FLOATING_POINT_BASELINE_DUAL" in audit.anomaly_flags

    # Exact MPS Anonymizer round-trip
    mktempdir() do tmp
      anon_path = joinpath(tmp, "anon_ns20.mps.gz")
      rperm = Random.randperm(MersenneTwister(42), 20)
      cperm = Random.randperm(MersenneTwister(99), 20)
      key = anonymize_mps_exact(ns20, anon_path; row_perm = rperm, col_perm = cperm)

      em_anon = with_logger(Logging.NullLogger()) do
        load_exact_model(anon_path)
      end
      @test em_anon.name == "ANONYMIZED"
      @test em_anon.varnames == ["v$j" for j = 1:20]

      # Permute true solution into anonymized space, verify exact feasibility, and map back
      x_anon = [x_true[cperm[new_j]] for new_j = 1:20]
      @test audit_primal(em_anon, x_anon).is_exact_feasible
      @test audit_primal(em_anon, x_anon).obj_exact == -2 // 1
      @test unanonymize_solution(x_anon, key.col_perm) == x_true

      # Verify Scratch gzip magic header validator rejects HTML redirects cleanly
      fake_html = joinpath(tmp, "redirect.sol.gz.part")
      write(fake_html, "<!DOCTYPE html><html><body>Redirect</body></html>")
      @test_throws ArgumentError ExactMIPVerify._verify_gzip_header(
        fake_html,
        "https://miplib.zib.de/downloads/solutions/fake/1/fake.sol.gz",
      )
      @test !isfile(fake_html)
    end
  end
end
