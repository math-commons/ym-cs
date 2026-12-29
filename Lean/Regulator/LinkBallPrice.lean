import ForwardStep
import BareExterior
import FlatSector
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}

/-- (M1) only needs a lower estimate on the small link product.
The width is in Wilson defect, so the angular width is of order B^(-1/2). -/
structure LinkBall (F : Field M → ℝ) (B C q : ℝ) : Prop where
  inside : ∀ U, (∀ e, defect (U e) ≤ B⁻¹) →
    F 1 * exp (-(C * count M)) ≤ F U
  upper : ∀ U, F U ≠ 0 → F U ≤ F 1 * exp (C * count M) * gauge (q*B) U

/-- The existing upper integral only uses the outer half of the face
envelope. Specialize it to the empty face condition. -/
theorem LinkBall.roof {q : ℝ} (e : LinkBall F B C q) : Envelope F B (-1) C q 0 where
  inner U a := by
    have h := (db _).trans (a 0 0 1)
    norm_num at h
  outer := e.upper

theorem LinkBall.lower {q : ℝ} (e : LinkBall F B C q)
    (v : Wide M) (a : Prices c D) (h : 1 ≤ u) (b : B = u^2)
    (p : ∀ U, 0 ≤ F U) (m : Integrable F (prior M))
    (g : ∀ k U, F (rotate k U) = F U) :
    F 1 * exp (floorLog M C 0 D u) ≤ ∫ U, F U ∂prior M := by
  have w : exp (-D - 3 * log u) ≤ ∫ z, ball ((u⁻¹)^2) z ∂haar := by
    rw [ball_test]
    exact a.lower u h
  let n := 2 * Fintype.card (Site M) + 1
  have l (U : Field M) (j : 0 < allLinks (ball ((u⁻¹)^2)) U) :=
    e.inside U (by rw [b,← inv_pow]; exact in_ball U j)
  refine le_trans ?_ (tree_lower v (weight_ball _) ((exp_pos _).trans_le w) m p g l)
  rw [floorLog,mul_zero,add_zero,neg_mul,exp_add,← mul_assoc,
    show 2*count M + 1 = (n:ℝ) by unfold n count; push_cast; rfl,Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le w n)
    (mul_nonneg (p 1) (exp_pos _).le)

end
end YMCS.Torus.Vacuum.Forest
