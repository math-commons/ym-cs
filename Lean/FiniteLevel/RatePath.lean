import RateSmallOdds
/-!
# A path to an arbitrary fixed terminal binary ratio
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle.Quant
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}

variable {m d₀ A B C H D E G U : ℝ}
variable {M I J : ℕ}

def joins (M J : ℕ) : ℕ → List Row → Bool
  | i, [] => decide (i = J ∧ i < M)
  | i, r::xs => checkRow M i r && joins M J r.z xs

theorem extend {xs : List Row} (p : 0 < M) (d : joins M J I xs)
    (h : Trace F) (c : 0 < R) (b : Wins F R 2 (ratio M I)) :
    0 < span xs ∧ Slab.defect F (R * span xs) ≤ 2 * ratio M J := by
  induction xs generalizing I R with
  | nil =>
    obtain ⟨rfl,j⟩ := of_decide_eq_true d
    rw [span,mul_one]
    exact ⟨one_pos,of_two b (ratio_valid p j)⟩
  | cons i xs ih =>
    obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp d
    obtain ⟨v,w⟩ := check_sound p f h c b
    obtain ⟨y,z⟩ := ih g (mul_pos c v) w
    rw [span,← mul_assoc]
    exact ⟨mul_pos v y,z⟩

lemma exp_bound (n : ℕ) (w : x ≤ n) : exp x ≤ (68/25:ℝ)^n := by
  refine (exp_le_exp.mpr (w.trans_eq (mul_one _).symm)).trans ?_
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _

lemma endpoint (n : ℕ) (h : x ≤ n) (k : b * (68/25:ℝ)^n ≤ 32/441) :
    b ≤ 32/441 * exp (-x) := by
  by_cases j : 0 ≤ b
  · rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (exp_bound n h) j).trans k
  exact (le_of_not_ge j).trans (by positivity)

#print axioms extend
#print axioms exp_bound
#print axioms endpoint
end YMCS.Marked.FiniteLevel.Rectangle.Quant
