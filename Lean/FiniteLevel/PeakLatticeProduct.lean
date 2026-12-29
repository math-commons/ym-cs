import PeakLatticeProjection
/-!
# The bilinear product error for sine variables on SU(2)
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
theorem sine_add (a b : SU) :
    ‖sine (a*b) - (sine a + sine b)‖ ≤ op.d a 1 * op.d b 1 := by
  rw [← lie_isometry,lie_sub,Colour.plus,← project_sine,← project_sine,← project_sine,
    ← map_add,← map_sub]
  have e : (a*b).val - 1 - ((a.val-1) + (b.val-1)) = (a.val-1)*(b.val-1) := by
    change a.val*b.val - 1 - _ = _
    rw [sub_mul,mul_sub,mul_one,one_mul]
    abel
  rw [e]
  exact (project_le _).trans (norm_mul_le _ _)

theorem sine_three {a b c : SU} (pa : op.d a 1 ≤ h^2) (pb : op.d b 1 ≤ h^2)
    (pc : op.d c 1 ≤ h^2) :
    ‖sine (a*b*c) - (sine a + sine b + sine c)‖ ≤ 3*h^4 := by
  have z₀ := op.triangle (a*b) b 1
  rw [show op.d (a*b) b = op.d a 1 by simpa using op.right b a 1] at z₀
  have x₀ := (sine_add (a*b) c).trans (mul_le_mul
    (z₀.trans (add_le_add pa pb)) pc (norm_nonneg _) (by positivity))
  have y₀ := (sine_add a b).trans (mul_le_mul pa pb (norm_nonneg _) (sq_nonneg _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (sine (a*b) + sine c) _).trans ?_
  rw [add_sub_add_right_eq_sub]
  linarith only [x₀,y₀]

lemma sine_turn (a b : SU) : sine (a*b*a⁻¹) = Colour.adjoint a (sine b) := by
  apply Colour.faithful
  change _ = Colour.lie (Colour.turn a (sine b))
  rw [represent,sine_lie,sine_lie]
  change a.val * b.val * (a⁻¹).val - ((a.val * b.val * (a⁻¹).val).trace.re/2) • (1:Block) = _
  rw [conjugated_trace,mul_sub,sub_mul,Matrix.mul_smul,mul_one,
    Matrix.smul_mul,Torus.mul_inv]

#print axioms sine_add
#print axioms sine_three
#print axioms sine_turn

end YMCS.Peak.Lattice
