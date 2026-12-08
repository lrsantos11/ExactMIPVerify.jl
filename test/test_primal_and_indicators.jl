@testset "Primal Auditing, Basis Rationalization, Indicators & Unbounded Rays" begin
  @testset "Mixed-integer + INDICATORS basis rationalization (recovering non-dyadic 1//3, 4//7)" begin
    # min 3 x1 + 7 x2 + y
    # s.t. 3 x1 + x2 == 2            (row c_eq)
    #      y == 1 ==> 7 x2 >= 4      (indicator row c_ind1: active when y = 1)
    #      y == 0 ==> x1 + x2 >= 100 (indicator row c_ind0: inactive when y = 1!)
    #      y in {0, 1}, x1, x2 >= 0 continuous
    # At y* = 1: 7 x2 >= 4 => x2* = 4//7, 3 x1* = 2 - 4//7 = 10//7 => x1* = 10//21!
    # Exact objective = 3*(10//21) + 7*(4//7) + 1 = 10//7 + 4 + 1 = 45//7!
    mps_mix = """
NAME          MixIndTest
ROWS
 N  OBJ
 E  c_eq
 G  c_ind1
 G  c_ind0
COLUMNS
    x1        OBJ                3.0    c_eq               3.0
    x1        c_ind0             1.0
    x2        OBJ                7.0    c_eq               1.0
    x2        c_ind1             7.0    c_ind0             1.0
    y         OBJ                1.0
RHS
    rhs       c_eq               2.0    c_ind1             4.0
    rhs       c_ind0           100.0
BOUNDS
 BV bnd       y
INDICATORS
 IF c_ind1    y                    1
 IF c_ind0    y                    0
ENDATA
"""
    em = with_logger(Logging.NullLogger()) do
      load_exact_model(IOBuffer(mps_mix))
    end
    @test length(em.lin_rows) == 1
    @test length(em.indicators) == 2

    # Perturbed Float64 candidate from a solver (.sol precision ~1e-7)
    x_float_noisy = [0.4761905, 0.5714286, 0.9999998]
    raw_audit = audit_primal(em, x_float_noisy)
    @test !raw_audit.is_exact_feasible
    @test raw_audit.is_tol_feasible

    # Rationalize via LP basis extraction -> must recover exact (10//21, 4//7, 1//1) with 0//1 violation!
    rat = rationalize_primal(em, x_float_noisy)
    @test rat.audit.is_exact_feasible
    @test rat.audit.max_violation == 0 // 1
    @test rat.x_exact == ExactRational[10 // 21, 4 // 7, 1 // 1]
    @test rat.audit.obj_exact == 45 // 7

    # Cross-check against JuMP GenericModel{Rational{BigInt}} primal_feasibility_report
    jm = to_jump_exact(em)
    vrefs = all_variables(jm)
    pt = Dict(vrefs[j] => rat.x_exact[j] for j = 1:3)
    @test isempty(primal_feasibility_report(jm, pt; atol = ExactRational(0)))

    # Multi-format .sol and .exact.sol.gz round-trip
    mktempdir() do tmp
      ex_path = joinpath(tmp, "cert.exact.sol.gz")
      write_exact_solution(ex_path, em, rat.x_exact)
      ps_reloaded = read_solution(em, ex_path)
      @test ps_reloaded.x == rat.x_exact
      @test ps_reloaded.reported_obj == 45 // 7
      @test audit_primal(em, ex_path).is_exact_feasible

      # Gurobi-style .sol
      grb_path = joinpath(tmp, "gurobi.sol")
      write(grb_path, "# Objective value = 6.4285714\nx1 0.4761905\nx2 0.5714286\ny 1\n")
      rat_grb = rationalize_primal(em, grb_path)
      @test rat_grb.audit.is_exact_feasible
      @test rat_grb.x_exact == ExactRational[10 // 21, 4 // 7, 1 // 1]

      # CPLEX XML .sol
      xml_path = joinpath(tmp, "cplex.sol")
      write(
        xml_path,
        """
<?xml version = "1.0" encoding="UTF-8" standalone="yes"?>
<CPLEXSolution version="1.2">
 <header objectiveValue="6.4285714"/>
 <variables>
  <variable name="x1" index="0" value="0.4761905"/>
  <variable name="x2" index="1" value="0.5714286"/>
  <variable name="y" index="2" value="1"/>
 </variables>
</CPLEXSolution>
""",
      )
      ps_xml = read_solution(em, xml_path)
      @test ps_xml.reported_obj == 64285714 // 10000000
      @test rationalize_primal(em, ps_xml).x_exact == ExactRational[10 // 21, 4 // 7, 1 // 1]
    end
  end

  @testset "Singleton-peeling sparse exact linear solver" begin
    # Almost-triangular 6x6 rational matrix with a 2x2 dense bump in the middle
    B = ExactRational[
      3//1 0//1 0//1 0//1 0//1 0//1;
      -1//2 2//1 0//1 0//1 0//1 0//1;
      0//1 1//3 5//1 -2//1 0//1 0//1;
      0//1 0//1 3//1 4//1 0//1 0//1;
      1//1 0//1 0//1 -1//5 7//1 1//2;
      0//1 0//1 0//1 0//1 0//1 -3//4
    ]
    x_true = ExactRational[1 // 3, -2 // 5, 4 // 7, -3 // 11, 5 // 13, 8 // 3]
    rhs = B * x_true
    x_sol = solve_exact_linear_system(sparse(B), rhs)
    @test x_sol == x_true
  end

  @testset "Unbounded mixed-integer ray verification" begin
    # min -2 z - x s.t. x - 2 z <= 0, x >= 0, z >= 0 integer (unbounded above!)
    mps_unb = """
NAME          UnboundedMIP
ROWS
 N  OBJ
 L  c1
COLUMNS
    x         OBJ               -1.0    c1                 1.0
    MARK0     'MARKER'  'INTORG'
    z         OBJ               -2.0    c1                -2.0
    MARK1     'MARKER'  'INTEND'
RHS
    rhs       c1                 0.0
BOUNDS
 PL bnd       z
ENDATA
"""
    em_u = with_logger(Logging.NullLogger()) do
      load_exact_model(IOBuffer(mps_unb))
    end

    # Valid discrete ray: x* = [0, 0], d* = [3//2, 1//1] (x_C moves by 3/2, z_I moves by 1 in Z!)
    rep_ok = verify_unbounded_ray(em_u, [0 // 1, 0 // 1], [3 // 2, 1 // 1])
    @test rep_ok.is_valid_unbounded_ray
    @test !rep_ok.is_continuous_ray
    @test rep_ok.directional_slope == -7 // 2

    # Invalid fractional integer ray: d_bad = [1//1, 1//2] violates z in Z for alpha = 1
    rep_bad = verify_unbounded_ray(em_u, [0 // 1, 0 // 1], [1 // 1, 1 // 2])
    @test !rep_bad.is_valid_unbounded_ray
    @test !rep_bad.ray_discrete_valid

    # Direct JuMP -> ExactModel constructor (including GenericModel{ExactRational} & INDICATORS round-trip)
    jm_rt = GenericModel{ExactRational}()
    @variable(jm_rt, x_b[1:3], Bin)
    @variable(jm_rt, y_c >= 0)
    @constraint(jm_rt, 2 * x_b[1] + 3 * x_b[2] + (1 // 3) * y_c >= 3)
    @constraint(jm_rt, x_b[3] => {y_c == 7 // 5})
    @objective(jm_rt, Min, x_b[1] + 2 * x_b[2] + 4 * x_b[3] + 3 * y_c + (1 // 2))
    em_rt = ExactModel(jm_rt; name = "JuMPDirect")
    @test em_rt.name == "JuMPDirect"
    @test length(em_rt.int_vars) == 3
    @test length(em_rt.cont_vars) == 1
    @test length(em_rt.indicators) == 1
    @test em_rt.c0 == 1 // 2
    @test audit_primal(em_rt, [1 // 1, 1 // 1, 1 // 1, 7 // 5]).is_exact_feasible
  end
end
