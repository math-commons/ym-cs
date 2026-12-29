import PulseControl
/-!
# The Weyl reflection reverses the signed rotation in the Haar frame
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

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

def mirror (N : Shape) : Line N := fun _ => YMCS.Ward.Link.flip 0

lemma flip_pulse (t : ℝ) : YMCS.Ward.Link.flip 0 * pulse t =
    pulse (-t) * YMCS.Ward.Link.flip 0 := by
  apply Subtype.ext
  change YMCS.Ward.Link.half 0 * Charge.energy tone (angle t) =
    Charge.energy tone (angle (-t)) * YMCS.Ward.Link.half 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [YMCS.Ward.Link.half,Charge.energy,Matrix.mul_diagonal,Matrix.diagonal_mul,tone,angle]

lemma flip_pin (x : Base N) (t : ℝ) :
    mirror N * (pin x t)⁻¹ = (pin x (-t))⁻¹ * mirror N := by
  funext i
  by_cases h : i = x
  · simp [mirror,pin,h,pulse_inv,flip_pulse]
  simp [pin,h]

lemma flip_kick (x : Base N) (t : ℝ) (a : Line N) (v : Rows (Line N) n) :
    kick (pin x (-t))⁻¹ (mirror N * a) v = kick (pin x t)⁻¹ a v := by
  funext i
  by_cases h : i = 0
  · simp only [kick,if_pos h,_root_.mul_inv_rev,mul_assoc,
      ← mul_assoc (pin x (-t))⁻¹ (mirror N),← flip_pin]
    simp
  · simp [kick,h]

lemma symmetry (β : ℝ) (j k n : ℕ) (x : Base N) (t : ℝ) :
    test β j k n x (-t) = test β j k n x t := by
  unfold test
  apply integral_congr_ae
  refine Eventually.of_forall fun X => ?_
  dsimp only
  conv_lhs => rw [← integral_mul_left_eq_self _ (mirror N)]
  simp only [flip_kick]

#print axioms flip_pulse
#print axioms flip_kick
#print axioms symmetry

end Pulse
end YMCS.Torus.WilsonLoop.Time
