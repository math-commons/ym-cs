import CloverShellSmoothAdjusted
/-! Arbitrary-order difference bound for actual centered multipoint products after division by the empty trace. -/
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
variable {w l h : ℕ} {ρ X Y : ℝ}
variable {x : Fin n → ℕ} {y : Fin n → Index} {p : Fin n → Label}

def centeredAt (β : ℝ) (k : ℤ) (m b : ℕ) (x : Fin n → ℕ) (y : Fin n → Index)
    (p : Fin n → Label) :=
  adjusted β k m b x y p (fun s j => meanAt β k m b (p j) s)

def centerCost (n h : ℕ) (B D : ℝ) :=
  quotientCost (multiCost n h B (max 1 (quotientCost (amplitude B) 2 D h))) 2 D h

lemma centerCost_pos (n h : ℕ) (B : ℝ) (w : 0 < D) : 0 < centerCost n h B D := by
  unfold centerCost
  apply quotient_positive _ w
  unfold multiCost
  have := allowance_pos
  positivity

theorem centered_window (g : 0 < β) (t : 0 < i) (q : stripCap β l i m b B)
    (u : 0 ≤ B) (e : r+(2*i+2*i*h) ≤ s) (m₀ : 8 ≤ r)
    (ma : 7 ≤ m) (ba : 7 ≤ b) (v : Apart x) (a₀ : ∀ j, x j+8 < r) (c : ∀ j, y j 2 = 0)
    (p : Fin n → Label)
    (z : 0 < D) (w : ∀ j ≤ h, D ≤ ‖pay β l m b (2*i) (s+j*d)‖) :
    Window d s h (d/(2*i:ℕ):ℝ) (centerCost n h B D) (centeredAt β l m b x y p) := by
  refine divide_window z (by positivity) w
    (adjusted_window g t q u e m₀ ma ba v a₀ c p (le_max_left _ _) ?_)
    (window_of_power (by omega) ?_)
  · intro j
    exact (normal_mean g.le t q (by omega) ma ba (p j) z w).raise (by positivity) (le_max_right _ _)
  intro j v z w
  have := Nat.mul_le_mul_left (2*i) v
  exact high_empty g.le t l m b d (by omega)
end Unpaired

end YMCS.Marked.Shell
end
