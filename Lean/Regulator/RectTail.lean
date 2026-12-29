import RectPower
import RectLogTail
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
open YMCS.SignedCover.TiltDisk
variable (a : Rect M N)

theorem Rect.close_log (h : Tall (2*n+1) M) (p : Close width U) :
    ‖(a.degree:ℂ)*logdet (mixed U) - logdet (mixed (a.copy U))‖ ≤
      8*count N * ratio^n * (1-ratio)⁻¹ := by
  have q : Close width (a.copy U) := fun i => p (a.project i.1,i.2)
  have u := logdet_tail _ (mixed_small p) n
  have v := logdet_tail _ (mixed_small q) n
  rw [WilsonBall.card_state] at u
  rw [WilsonBall.card_state,a.terms h] at v
  rw [show (a.degree:ℂ)*logdet (mixed U) - logdet (mixed (a.copy U)) =
      a.degree*(logdet (mixed U) + ∑ i ∈ range n, summand (mixed U) i) -
      (logdet (mixed (a.copy U)) + a.degree*∑ i ∈ range n, summand (mixed U) i) by ring]
  apply (norm_sub_le ..).trans
  rw [norm_mul,Complex.norm_natCast]
  refine (add_le_add (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)) v).trans_eq ?_
  rw [a.size]; ring

def tailCost (M : Shape) (m : ℕ) : ℝ :=
  8*count M * (1-ratio)⁻¹ * exp (-decayRate*m)

lemma tailCost_nn : 0 ≤ tailCost M m := by
  have := count_pos M
  have := sub_pos.mpr ratio_lt
  unfold tailCost
  positivity

theorem Rect.mixed_near (h : Tall m M) (u : 4 ≤ m) (p : Close width U) :
    Near 1 (tailCost N m) ((1-mixed U).det^a.degree) ((1-mixed (a.copy U)).det) := by
  have q : Close width (a.copy U) := fun i => p (a.project i.1,i.2)
  have e : 2*(m/4)+1 ≤ m := by omega
  have y := a.close_log (n := m/4) (fun i => e.trans (h i)) p
  refine ⟨_,y.trans ?_,?_⟩
  · unfold tailCost
    rw [mul_right_comm]
    have := sub_pos.mpr ratio_lt
    have := count_pos N
    exact mul_le_mul_of_nonneg_left (fall u) (by positivity)
  rw [← exp_logdet (mixed_small p),← exp_logdet (mixed_small q),mul_one,
    ← Complex.exp_add,add_sub_cancel,Complex.exp_nat_mul]

end Repeated

end
end YMCS.Torus.Vacuum.Forest
