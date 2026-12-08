@testset "Stefan Szeider (CP 2026) VORC Black-Box VIPR Synthesis" begin
  @testset "Continued-fraction bounded-denominator rationalization" begin
    @test continued_fraction_rational(0.0, 1_000_000) == 0 // 1
    @test continued_fraction_rational(0.5, 1_000_000) == 1 // 2
    @test continued_fraction_rational(0.333333333, 1_000_000) == 1 // 3
    @test continued_fraction_rational(-0.25, 1_000_000) == -1 // 4
    @test continued_fraction_rational(2.0 / 3.0, 1_000_000) == 2 // 3
    @test continued_fraction_rational(-5.0 / 3.0, 1_000_000) == -5 // 3

    # Verify Int128 safety at max_denom = 10^18 (highest cascade level)
    q_pi = continued_fraction_rational(Float64(pi), VORC_CASCADE_DENOMS[end])
    @test abs(Float64(q_pi) - Float64(pi)) < 1e-15
    @test_throws ArgumentError continued_fraction_rational(NaN, 1_000_000)
    @test_throws ArgumentError continued_fraction_rational(Inf, 1_000_000)
  end

  @testset "Szeider (2026, pp. 6–7) Running Example: 8-step binary VIPR proof" begin
    # min 2 x1 + 3 x2  s.t.  3 x1 + 2 x2 >= 4,  x1, x2 in {0, 1}
    # Unique optimal solution (x1, x2) = (1, 1) with z* = 5.
    mps_szeider = """
NAME SzeiderRunningExample
ROWS
 N OBJ
 G C4
COLUMNS
 x1 OBJ 2 C4 3
 x2 OBJ 3 C4 2
RHS
 rhs C4 4
BOUNDS
 BV bnd x1
 BV bnd x2
ENDATA
"""
    em_sz = with_logger(Logging.NullLogger()) do
      load_exact_model(IOBuffer(mps_szeider))
    end

    mktempdir() do tmp
      vipr_file = joinpath(tmp, "szeider_pp6_7.vipr")
      res = synthesize_vipr(em_sz; vipr_path = vipr_file, verify = true)

      @test res.status == :optimal_certified
      @test res.obj_exact == 5 // 1
      @test res.x_exact == ExactRational[1 // 1, 1 // 1]
      @test res.verification !== nothing && res.verification.is_valid

      # Verify exact structural correspondence with Szeider pp. 6–7:
      # 3 B&B nodes (root, left child x2 <= 0 Farkas, right child x2 >= 1 bound+rnd),
      # 8 DER lines (D0..D7: 3 lin, 2 rnd, 2 asm, 1 uns), all solved at lowest cascade level (D = 10^6)!
      @test res.stats.num_bnb_nodes == 3
      @test length(res.builder.derivations) == 8
      @test res.stats.num_lin_steps == 3
      @test res.stats.num_rnd_steps == 2
      @test res.stats.num_asm_steps == 2
      @test res.stats.num_uns_steps == 1
      @test res.stats.cascade_count == 0
      @test res.stats.max_cascade_denom == 1_000_000

      # Check denominators <= 3 across all derived {lin} multipliers, matching p. 7 of Szeider (2026)
      for d in res.builder.derivations
        if d.rule == :lin
          for (_, mult) in d.terms
            @test denominator(mult) <= 3
          end
        end
      end

      # Check VIPR 1.1 OBJ shorthand and independent file re-verification
      txt = read(vipr_file, String)
      @test occursin("VER 1.1", txt)
      @test occursin("RTP range 5 5", txt)
      @test occursin(" OBJ {", txt)
      v_disk = verify_vipr(vipr_file)
      @test v_disk.is_valid
      @test v_disk.certified_lb == 5 // 1
      @test v_disk.certified_ub == 5 // 1

      # Also verify VIPR 1.0 serialization compatibility (explicit LHS instead of OBJ shorthand)
      vipr_v10 = joinpath(tmp, "szeider_v10.vipr.gz")
      write_vipr(vipr_v10, res.builder; version = "1.0")
      @test verify_vipr(vipr_v10).is_valid
    end
  end

  @testset "Mixed-Integer Continuous SOL Rationalization + Free-Variable Elimination" begin
    # MIP with non-dyadic continuous variable y and free continuous variable w:
    # min 3 z + 7 y + 0 w
    # s.t. 2 z + 3 y >= 4
    #      w - y == 2       (w is FR / free! Tests Step 2 free-variable constraint elimination)
    #      z in {0, 1, 2},  y >= 0
    # Integer choices:
    # - z = 0 => 3 y >= 4 => y = 4/3, w = 10/3 => obj = 28/3 = 9.333...
    # - z = 1 => 3 y >= 2 => y = 2/3, w = 8/3  => obj = 3 + 14/3 = 23/3 = 7.666...
    # - z = 2 => 3 y >= 0 => y = 0,   w = 2    => obj = 6 (unique optimum, non-trivial B&B!)
    mps_mip = """
NAME MixedFreeVORC
ROWS
 N OBJ
 G c1
 E c2
COLUMNS
    MARK0000  'MARKER'                 'INTORG'
    z         OBJ       3.0            c1        2.0
    MARK0001  'MARKER'                 'INTEND'
    y         OBJ       7.0            c1        3.0
    y         c2        -1.0
    w         c2        1.0
RHS
    rhs       c1        4.0            c2        2.0
BOUNDS
 UP bnd       z         2.0
 FR bnd       w
ENDATA
"""
    em_mip = with_logger(Logging.NullLogger()) do
      load_exact_model(IOBuffer(mps_mip))
    end
    res_mip = synthesize_vipr(em_mip; search = :bestfs, strong_branching = true, verify = true)
    @test res_mip.status == :optimal_certified
    @test res_mip.obj_exact == 6 // 1
    @test res_mip.x_exact == ExactRational[2 // 1, 0 // 1, 2 // 1]
    @test res_mip.verification.is_valid
  end

  @testset "Maximization ILP with Root Propagation & Nonzero c0 Offset" begin
    # max 10 + 5 x1 + 4 x2  s.t.  6 x1 + 4 x2 <= 24,  x1 + 2 x2 <= 6,  x1, x2 in Z_+ (unbounded UP in BOUNDS!)
    # Certified root propagation (`propagate = true`) must deduce finite upper bounds x1 <= 4, x2 <= 3
    # inside VIPR before B&B!
    # Feasible integers: (3, 1) -> 10 + 19 = 29; (2, 2) -> 10 + 18 = 28; (4, 0) -> 10 + 20 = 30 (optimal!)
    mps_max = """
NAME MaxPropVORC
OBJSENSE MAX
ROWS
 N OBJ
 L c1
 L c2
COLUMNS
    MARK0000  'MARKER'                 'INTORG'
    x1        OBJ       5              c1        6
    x1        c2        1
    x2        OBJ       4              c1        4
    x2        c2        2
    MARK0001  'MARKER'                 'INTEND'
RHS
    rhs       OBJ       -10
    rhs       c1        24             c2        6
BOUNDS
 PL bnd       x1
 PL bnd       x2
ENDATA
"""
    em_max = with_logger(Logging.NullLogger()) do
      load_exact_model(IOBuffer(mps_max))
    end
    @test em_max.objsense == :max
    @test em_max.c0 == 10 // 1

    res_max = synthesize_vipr(em_max; propagate = true, search = :dfs, verify = true)
    @test res_max.status == :optimal_certified
    @test res_max.obj_exact == 30 // 1
    @test res_max.stats.num_propagated_bounds >= 2
    @test res_max.verification.is_valid
  end

  @testset "MIP Infeasibility Certificate (`RTP infeas`) with Feasible LP Relaxation" begin
    # LP-feasible but integer-infeasible binary system:
    # 2 x1 + 2 x2 == 3,  x1, x2 in {0, 1}  (LP feasible at x1 = 1, x2 = 1/2!)
    mps_inf = """
NAME InfeasMIPVORC
ROWS
 N OBJ
 E c1
COLUMNS
 x1 OBJ 1 c1 2
 x2 OBJ 1 c1 2
RHS
 rhs c1 3
BOUNDS
 BV bnd x1
 BV bnd x2
ENDATA
"""
    em_inf = with_logger(Logging.NullLogger()) do
      load_exact_model(IOBuffer(mps_inf))
    end
    mktempdir() do tmp
      inf_vipr = joinpath(tmp, "infeas_mip.vipr")
      # Let synthesize_vipr auto-detect MIP infeasibility from HiGHS and construct RTP infeas proof!
      res_inf = synthesize_vipr(em_inf; vipr_path = inf_vipr, verify = true)
      @test res_inf.status == :infeasible_certified
      @test res_inf.verification.is_valid
      @test res_inf.verification.rtp_kind == :infeasible
      @test occursin("RTP infeas", read(inf_vipr, String))
    end
  end

  @testset "Neumaier & Shcherbina (2004) Pathological 20-var MIP (`ns20`) VIPR Optimality Proof" begin
    ns20 = neumaier_shcherbina_mip(; n = 20, s = 6)
    x_true = ExactRational[isodd(j) ? 1 // 1 : 2 // 1 for j = 1:20]
    res_ns = synthesize_vipr(
      ns20;
      x_star = x_true,
      propagate = true,
      strong_branching = true,
      verify = true,
    )
    @test res_ns.status == :optimal_certified
    @test res_ns.obj_exact == -2 // 1
    @test res_ns.verification !== nothing && res_ns.verification.is_valid
  end

  @testset "Root Cutting Planes: Construction A (2-line CG) & Construction B (5-line GMI)" begin
    # 1. Construction A (:cg) on Szeider pp. 6–7 running example:
    #    1 fractional-shift CG cut (x1 + x2 >= 2) solves the problem at the ROOT NODE (1 B&B node,
    #    ZERO branching assumptions!) in fewer DER lines than pure VORC's 8-step tree!
    mps_sz = """
NAME SzeiderWithCG
ROWS
 N OBJ
 G C4
COLUMNS
 x1 OBJ 2 C4 3
 x2 OBJ 3 C4 2
RHS
 rhs C4 4
BOUNDS
 BV bnd x1
 BV bnd x2
ENDATA
"""
    em_sz = with_logger(Logging.NullLogger()) do
      load_exact_model(IOBuffer(mps_sz))
    end
    res_cg = synthesize_vipr(em_sz; cut_rounds = 3, cut_mode = :cg, verify = true)
    @test res_cg.status == :optimal_certified
    @test res_cg.obj_exact == 5 // 1
    @test res_cg.stats.num_cg_cuts >= 1
    @test res_cg.stats.num_bnb_nodes == 1
    @test res_cg.stats.num_asm_steps == 0
    @test res_cg.verification.is_valid

    # 2. Construction B (:gmi) on a Mixed-Integer Program with continuous y >= 0 and free w:
    #    min 3 z + 7 y  s.t.  2 z + 3 y >= 4, w - y == 2, z in {0, 1, 2}, y >= 0, w free
    #    LP optimum has y = 0, z = 2? Wait: test a MIP with fractional LP optimum z* = 3/2, y* = 0:
    #    min 2 z + 10 y  s.t.  2 z + 5 y >= 3,  w - y == 1,  z in {0, 1, 2},  y >= 0, w free
    #    - LP optimum: y = 0, z = 3/2 (obj = 3.0)
    #    - Integer z = 1 => 5 y >= 1 => y = 1/5 => obj = 2 + 2 = 4
    #    - Integer z = 2 => y = 0   => obj = 4 (OPT = 4!)
    #    One 5-line GMI cut on z + 5/2 y >= 3/2 derives z + 5 y >= 2 (valid for both z <= 1 and z >= 2!),
    #    raising the root LP bound directly to 4.0 and closing at the ROOT NODE (1 B&B node)!
    mps_gmi = """
NAME MixedGMIRoot
ROWS
 N OBJ
 G c1
 E c2
COLUMNS
    MARK0000  'MARKER'                 'INTORG'
    z         OBJ       2.0            c1        2.0
    MARK0001  'MARKER'                 'INTEND'
    y         OBJ       10.0           c1        5.0
    y         c2        -1.0
    w         c2        1.0
RHS
    rhs       c1        3.0            c2        1.0
BOUNDS
 UP bnd       z         2.0
 FR bnd       w
ENDATA
"""
    em_gmi = with_logger(Logging.NullLogger()) do
      load_exact_model(IOBuffer(mps_gmi))
    end
    res_gmi = synthesize_vipr(em_gmi; cut_rounds = 2, cut_mode = :gmi, verify = true)
    @test res_gmi.status == :optimal_certified
    @test res_gmi.obj_exact == 4 // 1
    @test res_gmi.stats.num_gmi_cuts >= 1
    @test res_gmi.stats.num_bnb_nodes == 1
    @test res_gmi.verification.is_valid

    # 3. GCD Strengthening (3 x1 + 6 x2 -> x1 + 2 x2 >= 2) + Active-Cut DAG Compression via ExactModel(JuMP):
    jm_gcd = GenericModel{ExactRational}()
    @variable(jm_gcd, 0 <= x_g[1:2] <= 3, Int)
    @constraint(jm_gcd, 2 * x_g[1] + 6 * x_g[2] >= 3)
    @constraint(jm_gcd, 6 * x_g[1] + 2 * x_g[2] >= 3)
    @objective(jm_gcd, Min, x_g[1] + x_g[2])
    em_gcd = ExactModel(jm_gcd; name = "GCDSymmetric")
    res_gcd = synthesize_vipr(
      em_gcd;
      cut_rounds = 2,
      cut_mode = :cg,
      active_cuts_only = true,
      verify = true,
    )
    @test res_gcd.status == :optimal_certified
    @test res_gcd.obj_exact == 2 // 1
    @test res_gcd.stats.num_bnb_nodes == 1
    @test res_gcd.stats.num_asm_steps == 0
    @test res_gcd.verification.is_valid
  end
end
