module ExactMIPVerifyNemoExt

using ExactMIPVerify
using ExactMIPVerify: ExactRational, AbstractExactLinearBackend
using Nemo

struct NemoFLINTBackend <: AbstractExactLinearBackend end

function __init__()
  ExactMIPVerify._set_linear_backend!(NemoFLINTBackend())
end

function ExactMIPVerify._solve_dense_exact(
  ::NemoFLINTBackend,
  B::Matrix{ExactRational},
  rhs::Vector{ExactRational},
)
  k = length(rhs)
  k == 0 && return ExactRational[]
  M = matrix(QQ, k, k, [QQ(numerator(B[i, j]), denominator(B[i, j])) for i = 1:k, j = 1:k])
  b_mat = matrix(QQ, k, 1, [QQ(numerator(rhs[i]), denominator(rhs[i])) for i = 1:k])
  flint_sol = Nemo.solve(M, b_mat; side = :right)
  out = Vector{ExactRational}(undef, k)
  for i = 1:k
    q = flint_sol[i, 1]
    out[i] = BigInt(numerator(q)) // BigInt(denominator(q))
  end
  return out
end

end # module ExactMIPVerifyNemoExt
