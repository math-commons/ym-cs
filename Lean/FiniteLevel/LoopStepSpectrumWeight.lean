import LoopStepSpectrumIff
/-!
# Comparison between the reciprocal Laplace power and the energy scale
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Spectral
open Real

variable {x y a s : ℝ}

lemma below (hx : 0 ≤ x) (hs : 0 ≤ s) :
    (1+x)^(-(2*s)) ≤ (1+x^2)^(-s) := by
  have eq : (1+x)^(-(2*s)) = ((1+x)^2)^(-s) := by
    rw [show -(2*s) = ((2:ℕ):ℝ)*(-s) by push_cast;ring,
      Real.rpow_natCast_mul (by positivity)]
  rw [eq,Real.rpow_neg (by positivity : 0 ≤ (1+x)^2),
      Real.rpow_neg (by positivity : 0 ≤ 1+x^2)]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (Real.rpow_le_rpow (by positivity) (by nlinarith) hs)

lemma above (hx : 0 ≤ x) (hs : 0 ≤ s) :
    (1+x^2)^(-s) ≤ 2^s * (1+x)^(-(2*s)) := by
  have eq : (1+x)^(-(2*s)) = ((1+x)^2)^(-s) := by
    rw [show -(2*s) = ((2:ℕ):ℝ)*(-s) by push_cast;ring,
      Real.rpow_natCast_mul (by positivity)]
  rw [eq,Real.rpow_neg (by positivity : 0 ≤ (1+x)^2),
      Real.rpow_neg (by positivity : 0 ≤ 1+x^2),← div_eq_mul_inv]
  rw [inv_le_iff_one_le_mul₀ (by positivity),mul_comm,← mul_div_assoc,
      one_le_div (by positivity),← Real.mul_rpow (by positivity) (by norm_num)]
  exact Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (x-1)]) hs

end Spectral
end Step

#print axioms Step.Spectral.below
#print axioms Step.Spectral.above

end YMCS.Torus.WilsonLoop.Time
