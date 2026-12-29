import LightMass
import FiveBoxLimit
/-!
# Actual omitted and odd thermal weights on the initial Wilson grid
Only the odd modes need information beyond the ordinary five boxes.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

open Torus.ShortTrace

lemma thirty_two (r : ℕ) : startAt r = 32 * tiny := by
  rw [seed_exact,tiny]; norm_num

def Inside (r x y : ℕ) := 0 < x ∧ 0 < y ∧ x*y ≤ spanAt r^2

namespace Schedule
variable {B : Schedule} {l j r x y : ℕ}

lemma relative (B : Schedule) (l j x y i : ℕ) :
    B.weights l j 1 x y i = B.scaledWeights l j x y i / B.scaledWeights l j x y 0 := by
  unfold weights scaledWeights Stress.unitWeight
  rw [one_mul,div_pow,mul_div_mul_left _ _ (exp_pos _).ne']

lemma original_three (a : Fit (B.logs l j) r) (v : Inside r x y) :
    ThreeNear (fun t => primed (B.logs l j) (t,x,y)) (exp (offset (B.logs l j))) tiny :=
  grid_three (fit_grid a).2 v.1 v.2.1 v.2.2

lemma top_half (a : Fit (B.logs l j) r) (v : Inside r x y) :
    1/2 ≤ B.scaledWeights l j x y 0 :=
  heavy_top (B.line l j x y) (original_three a v) (fit_grid a).1

lemma in_ground {z t : ℝ} (h : 1/2 ≤ t) (u : z ≤ 16*tiny) :
    z/t ≤ startAt r := by
  rw [thirty_two,div_le_iff₀ (by linarith only [h] : 0 < t)]
  unfold tiny at *
  linarith only [h,u]

theorem initial_tail (a : Fit (B.logs l j) r) (v : Inside r x y) :
    B.tailAt l j r 1 x y ≤ startAt r := by
  unfold tailAt
  simp_rw [relative]
  rw [tsum_div_const]
  exact in_ground (top_half a v) (tail_small (B.line l j x y) (original_three a v) a.count)

def OnlyLight (B : Schedule) (l j : ℕ) (U : Modes) (x y : ℕ) :=
  ∀ i ∈ U x y, B.scaledWeights l j x y i ≤ 1/2

theorem initial_odd (a : Fit (B.logs l j) r) (v : Inside r x y)
    {U : Modes} (b : B.OnlyLight l j U x y) :
    B.oddAt l j U 1 x y ≤ startAt r := by
  have e (i : ℕ) : (U x y).indicator (B.weights l j 1 x y) i =
      (U x y).indicator (B.scaledWeights l j x y) i / B.scaledWeights l j x y 0 := by
    by_cases w : i ∈ U x y
    · rw [Set.indicator_of_mem w,Set.indicator_of_mem w,relative]
    rw [Set.indicator_of_notMem w,Set.indicator_of_notMem w,zero_div]
  unfold oddAt
  simp_rw [e]
  rw [tsum_div_const]
  exact in_ground (top_half a v)
    (subset_small (B.line l j x y) (original_three a v) b)

theorem initial_rate (a : Fit (B.logs l j) r) {U : Modes}
    (b : ∀ x y : ℕ, 2 ≤ x → x ≤ spanAt r → Even x → 2 ≤ y → y ≤ spanAt r →
        B.OnlyLight l j U x y) : Initial r (B.rate l j r U) := by
  intro x y m n e g h i
  have v : Inside r x y := ⟨two_pos.trans_le m,two_pos.trans_le g,by rw [sq]; exact Nat.mul_le_mul n h⟩
  have z : Inside r y x := ⟨v.2.1,v.1,by rw [Nat.mul_comm]; exact v.2.2⟩
  exact max_le (max_le (initial_tail a v) (initial_odd a v (b x y m n e g h)))
    (max_le (initial_tail a z) (initial_odd a z (b y x g h i m n)))
end Schedule

#print axioms thirty_two
#print axioms Schedule.relative
#print axioms Schedule.top_half
#print axioms Schedule.initial_tail
#print axioms Schedule.initial_odd
#print axioms Schedule.initial_rate

end FiveBox
end YMCS.Marked.FiniteLevel
