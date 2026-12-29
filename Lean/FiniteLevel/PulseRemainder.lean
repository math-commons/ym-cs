import PulseSmall
/-!
# Uniform quadratic remainder with a bounded transfer spectrum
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


variable {D : ℝ}
def Mix.slope (A : Mix I D) := ∑ i, (A.w i:ℂ)*(A.z i:ℂ)

lemma Mix.remainder (A : Mix I D) {z : ℂ} (v : D*‖z‖ ≤ 1) :
    ‖A.eval z - A.eval 0 - A.slope*z‖ ≤ (D*‖z‖)^2 * (A.eval 0).re := by
  simp only [Mix.eval,Mix.slope,mul_zero,Complex.exp_zero,mul_one,sum_mul,
    ← sum_sub_distrib,Complex.re_sum,Complex.ofReal_re,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub_one,mul_assoc,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (A.nonnegative i), mul_comm (_^2)]
  have h : ‖(A.z i:ℂ)*z‖ ≤ D * ‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (A.cap i) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left ((Complex.norm_exp_sub_one_sub_id_le (h.trans v)).trans
    (pow_le_pow_left₀ (norm_nonneg _) h _)) (A.nonnegative i)

lemma Mix.flat (A : Mix I D) {z : ℂ} (v : D*‖z‖ ≤ 1) (w : A.eval (-z) = A.eval z) :
    ‖A.eval z - A.eval 0‖ ≤ (D*‖z‖)^2 * (A.eval 0).re := by
  have h := A.remainder v
  have u := A.remainder (z:=-z) (by rwa [norm_neg])
  rw [norm_neg,w,mul_neg,sub_neg_eq_add] at u
  have a := (norm_add_le _ _).trans (add_le_add h u)
  rw [show ∀ x y : ℂ, (x-y)+(x+y)=2*x by intros;ring,norm_mul,Complex.norm_ofNat] at a
  linarith only [a]

#print axioms Mix.remainder
#print axioms Mix.flat

end Pulse
end YMCS.Torus.WilsonLoop.Time
