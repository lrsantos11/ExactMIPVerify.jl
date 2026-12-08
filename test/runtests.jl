using Test
using Logging
using Random
using LinearAlgebra
using SparseArrays
using JuMP
using HiGHS
using IntervalArithmetic
using ExactMIPVerify

@testset "ExactMIPVerify.jl" begin
  include("test_neumaier_shcherbina.jl")
  include("test_primal_and_indicators.jl")
  include("test_vipr_and_llm4mip.jl")
  include("test_vorc.jl")
end
