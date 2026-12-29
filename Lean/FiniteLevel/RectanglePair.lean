import EntropyBinary
import FourthTenth
/-!
# The two-state comparison and the forbidden interval for individual probabilities
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}
def pair (a p : ℝ) := p^a + (1-p)^a

def Small (p : ℝ) := 0 ≤ p ∧ p < 1/2

lemma Small.lt (m : Small p) : p < 1-p := by linarith [m.2]

lemma Small.rest (m : Small p) : 0 < 1-p := m.1.trans_lt m.lt

lemma pair_gap (m : Small p) (e : 1 < a) (l : p < x) (r : x < 1-p) :
    pair a x < pair a p := by
  have b := strictConvexOn_rpow e
  have j := b.slope_strict_mono_adjacent m.1 m.rest.le l r
  have t := b.slope_strict_mono_adjacent m.1 m.rest.le
    (show p < 1-x by linarith) (show 1-x < 1-p by linarith)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)] at j t
  unfold pair
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr m.lt.le)
  linarith only [j,t]

lemma pair_mono (m : Small p) (e : 1 < a) (l : p ≤ q) (r : q ≤ 1/2) :
    pair a q ≤ pair a p := by
  rcases l.eq_or_lt with h|h
  · rw [h]
  exact (pair_gap m e h (by linarith [m.2])).le

lemma top_lower (w : HeatList f X) (z : f 1 = 0) (e : 1 < a) :
    exp (f a) ≤ X 0 ^ (a-1) := by
  have u := w.2.2 1 one_pos
  simp only [z,exp_zero,rpow_one] at u
  have y := u.mul_left (X 0 ^ (a-1))
  rw [mul_one] at y
  refine hasSum_le (fun i => ?_) (w.2.2 _ (one_pos.trans e)) y
  rw [break_power (w.1 i) e.le,rpow_one]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow (w.1 i) (w.2.1 (Nat.zero_le i)) (sub_nonneg.mpr e.le)) (w.1 i)

theorem outside (w : HeatList f X) (z : f 1 = 0) (e : 1 < a) (m : Small p)
    (j : pair a p ≤ exp (f a)) (i : ℕ) : X i ≤ p ∨ 1-p ≤ X i := by
  have v : p < X 0 := by
    by_contra! h
    have r := (j.trans (top_lower w z e)).trans (rpow_le_rpow (w.1 _) h (sub_nonneg.mpr e.le))
    have t := mul_lt_mul_of_pos_right
      (rpow_lt_rpow m.1 m.lt (sub_pos.mpr e)) m.rest
    rw [pair,break_power m.1 e.le,break_power m.rest.le e.le,rpow_one,rpow_one] at r
    linarith only [r,t]
  have k : 1-p ≤ X 0 := by
    by_contra! h
    exact (pair_gap m e v h).not_ge (j.trans (tail_power w z e.le))
  cases i with
  | zero => exact Or.inr k
  | succ i =>
    have l := w.sides 1 one_pos
    have g := w.rest_lower 1 one_pos
    simp only [sum_range_one,z,exp_zero,rpow_one] at l g
    exact Or.inl ((w.2.1 (show 1 ≤ i+1 by omega)).trans (by linarith only [l,g,k]))

#print axioms pair_gap
#print axioms pair_mono
#print axioms top_lower
#print axioms outside
end YMCS.Marked.FiniteLevel.Rectangle
