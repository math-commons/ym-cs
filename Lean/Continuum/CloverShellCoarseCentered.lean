import CloverShellCoarseAdjusted
/-! All-order finite window estimate for the genuinely centered product, with no time separation required. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {v₀ w₀ : Fin n → Index} {h l : ℕ} {B₀ : ℝ}

def plateAt (β : ℝ) (k : ℤ) (m b : ℕ) (v₀ w₀ : Fin n → Index)
    (p : Fin n → Label) :=
  plateAdjusted β k m b v₀ w₀ p (fun s j => meanAt β k m b (p j) s)

def boxCost (n h : ℕ) (B B₀ D : ℝ) :=
  quotientCost (plateCost n h B (max 1 (quotientCost (amplitude B₀) 2 D h))) 2 D h

lemma boxCost_pos (n h : ℕ) (B B₀ : ℝ) (n₀ : 0 < n) (w : 0 < D) : 0 < boxCost n h B B₀ D := by
  unfold boxCost
  apply quotient_positive _ w
  unfold plateCost
  have := groupBudget_pos n₀
  positivity

theorem box_window (g : 0 < β) (t : 0 < i) (q : PlanePrice β l n i m b B)
    (n₀ : 0 < n) (e : r+(2*i+2*i*h) ≤ s) (m₀ : 8 ≤ r)
    (ma : 7 ≤ m) (ba : 7 ≤ b) (c : FitsBox i m b r v₀ w₀)
    (p : Fin n → Label) (q₀ : stripCap β l i m b B₀)
    (z : 0 < D) (w : ∀ j ≤ h, D ≤ ‖pay β l m b (2*i) (s+j*d)‖) :
    Window d s h (d/(2*i:ℕ):ℝ) (boxCost n h B B₀ D) (plateAt β l m b v₀ w₀ p) := by
  refine divide_window z (by positivity) w
    (plateAdjusted_window g t q n₀ e m₀ ma ba c p (le_max_left _ _) ?_)
    (window_of_power (by omega) ?_)
  · intro j
    exact (normal_mean g.le t q₀ (by omega) ma ba (p j) z w).raise (by positivity) (le_max_right _ _)
  intro j v z w
  have := Nat.mul_le_mul_left (2*i) v
  exact high_empty g.le t l m b d (by omega)
end Unpaired

end YMCS.Marked.Shell
end
