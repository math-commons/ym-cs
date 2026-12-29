import PeakShiftStable
import LevelMomentSpin
/-!
# The real color isometry and adjoint action in the operator norm
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
theorem lie_isometry (u : Colour.Triple) : ‖Colour.lie u‖ = ‖u‖ := by
  have e : star (Colour.lie u) = (Colour.lie u).adjugate := by
    change (Colour.lie u)ᴴ = _
    rw [Colour.skew,adjugate_fin_two,Colour.lie]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [algebra]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq,← CStarRing.norm_star_mul_self,e,adjugate_mul,Colour.measure,norm_smul,norm_one,
    mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

lemma lie_sub (u v : Colour.Triple) : Colour.lie (u-v) = Colour.lie u - Colour.lie v := by
  rw [sub_eq_add_neg,Colour.plus,← neg_one_smul ℝ v,Colour.times,neg_one_smul,
    sub_eq_add_neg]

lemma adj_mul (g f : SU) (u : Colour.Triple) :
    Colour.adjoint (g*f) u = Colour.adjoint g (Colour.adjoint f u) := by
  apply Colour.faithful
  change Colour.lie (turn _ _) = Colour.lie (turn _ (turn _ _))
  rw [represent,represent,represent,_root_.mul_inv_rev]
  simp [Matrix.mul_assoc]

lemma adj_one (u : Colour.Triple) : Colour.adjoint 1 u = u := by
  apply Colour.faithful
  change Colour.lie (Colour.turn 1 u) = _
  rw [represent,inv_one]
  simp

#print axioms lie_isometry
#print axioms adj_mul
#print axioms adj_one

end YMCS.Peak.Lattice
