import HeatFiber
set_option autoImplicit false
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace YMCS.Conditioning
variable {I J : Type} [Fintype I] {K C δ : ℝ}

/-- The same scalar estimate handles a conditional resample over an
old law with sitewise fourth roots at most 4 and the original law.
Input is the integrated divergence inequality. -/
theorem fourth {M r : ℝ} (q : r ≤ 1/12)
    (h : M^4 ≤ 5*M^2 + M^3*(1+r*(4+M))) : M ≤ 4 := by
  by_contra! u
  have t : 0 < M := by linarith only [u]
  have w := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ 4+M))
    (by positivity : 0 ≤ M^3)
  have y : 0 < 11*M^2-16*M-60 := by
    nlinarith only [u,sq_nonneg (M-4)]
  linarith only [w,h,mul_pos (by positivity : 0 < M^2) y]

theorem variance {V r : ℝ} (q : r ≤ 1/12) (h : (1-r)*V ≤ 3) : V ≤ 6 := by
  by_contra! u
  nlinarith only [u,h,mul_le_mul_of_nonneg_right q (by linarith only [u] : 0 ≤ V)]

end YMCS.Conditioning
end
