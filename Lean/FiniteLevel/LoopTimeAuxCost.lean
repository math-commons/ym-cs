import LoopTimeAuxBounds
/-!
# Endpoint costs at the actual two seams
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open YMCS.StripPrice.Cut (frame Frame)
open WilsonSlice (Mat)
variable {I : Type} [Fintype I] [DecidableEq I] {A P S : Mat I} {c : ℝ}

namespace Aux

lemma first_bound (x : X I) : ‖exterior (upShear (ket x))‖ ≤ 3 := by
  have q : upShear (ket x) = (1:Mat (Extra I)) + Matrix.single (.inl x) (.inr ()) 1 := by
    ext (i|i) (j|j) <;> simp [upShear,Matrix.single,Matrix.one_apply,ket]
  rw [q]
  exact shear_bound (by simp) (by simp)

lemma first_negative (x : X I) : ‖exterior (upShear (-(ket x)))‖ ≤ 3 := by
  have q : upShear (-ket x) = (1:Mat (Extra I)) + Matrix.single (.inl x) (.inr ()) (-1) := by
    ext (i|i) (j|j) <;> simp [upShear,Matrix.single,Matrix.one_apply,ket]
    split <;> simp
  rw [q]
  exact shear_bound (by simp) (by simp)

lemma last_bound (x : X I) : ‖exterior (downShear (-(bra x)))‖ ≤ 3 := by
  have q : downShear (-(bra x)) = (1:Mat (Extra I)) + Matrix.single (.inr ()) (.inl x) (-1) := by
    ext (i|i) (j|j) <;> simp [downShear,Matrix.single,Matrix.one_apply,bra]
    split <;> simp
  rw [q]
  exact shear_bound (by simp) (by simp)

lemma last_pulse {n : ℕ} (x : X I) (s t : T n) :
    ‖exterior (downShear (-(pulseAt s (bra x) t)))‖ ≤ if t=s then (3:ℝ) else 1 := by
  by_cases a : t=s
  · simpa only [pulseAt,if_pos a] using last_bound x
  have z : downShear (0 : Matrix Unit (X I) ℂ) = 1 := by simp [downShear]
  simp only [pulseAt,if_neg a,neg_zero,z]
  exact exterior_bound _ (by simp)

end Aux
end Charge

#print axioms Charge.Aux.first_bound
#print axioms Charge.Aux.first_negative
#print axioms Charge.Aux.last_bound
#print axioms Charge.Aux.last_pulse

end YMCS.Torus.WilsonLoop.Time
