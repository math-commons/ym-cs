import PeakLatticeLie
/-!
# Exact first variation of a color rotation and a sharp norm bound
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
def bracket (g : SU) (X : Block) := g.val * X - X * g.val

lemma bracket_small (g : SU) (X : Block) :
    ‖bracket g X‖ ≤ 2 * op.d g 1 * ‖X‖ := by
  have eq : bracket g X = (g.val-1) * X - X * (g.val-1) := by
    rw [bracket,sub_mul,mul_sub,one_mul,mul_one]; abel
  rw [eq]
  refine (norm_sub_le _ _).trans
    ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
  change _ = 2 * ‖g.val-1‖ * ‖X‖
  ring

lemma lie_adj (g : SU) (u : Colour.Triple) :
    Colour.lie (Colour.adjoint g u - u) = bracket g (Colour.lie u) * (g⁻¹).val := by
  rw [lie_sub,show Colour.adjoint g u = Colour.turn g u from rfl,represent,bracket,sub_mul,
    Matrix.mul_assoc (Colour.lie u),Torus.mul_inv,mul_one]

theorem turn_small (g : SU) (u : Colour.Triple) :
    ‖Colour.adjoint g u - u‖ ≤ 2 * op.d g 1 * ‖u‖ := by
  rw [← lie_isometry,lie_adj,show ∀ X : Block, ‖X * (g⁻¹).val‖ = ‖X‖ from
    fun X => CStarRing.norm_mul_coe_unitary X (asUnitary g⁻¹),
    ← lie_isometry u]
  exact bracket_small _ _

theorem second_order (g : SU) (u : Colour.Triple) :
    ‖Colour.lie (Colour.adjoint g u - u) - bracket g (Colour.lie u)‖ ≤
      2 * (op.d g 1)^2 * ‖u‖ := by
  have e : ‖(g⁻¹).val - 1‖ = op.d g 1 := by
    change op.d g⁻¹ 1 = _
    rw [← op.left g,mul_inv_cancel,mul_one]
    exact norm_sub_rev _ _
  rw [lie_adj,show ∀ A B : Block, A * B - A = A * (B-1) by intros; rw [mul_sub,mul_one]]
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (bracket_small _ _)
    (norm_nonneg _)).trans_eq ?_)
  rw [e,lie_isometry]
  ring

#print axioms turn_small
#print axioms second_order

end YMCS.Peak.Lattice
