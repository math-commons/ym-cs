import PhaseWords

set_option autoImplicit false
open Finset MeasureTheory
open scoped Classical
namespace YMCS.PeriodicCoefficient
noncomputable section
open AbsoluteComposition AbsoluteSeries Occurrence Evaluation
variable {α : Type} [Fintype α] {r B : ℝ}

open Degrees

def total (r : ℝ) (X : Series α) := ∑' m, r^deg m * ‖entry m X‖

theorem total_le (X : Series α) (h : 0 ≤ r) (e : r ≤ 1) (u : 0 ≤ B)
    (b : ∀ m, r^deg m * ‖entry m X‖ ≤ B) (d : ℕ) :
    total r X ≤ ((Fintype.card α:ℝ) + 1)^d * B + r^d * ‖X‖ := by
  let C := fun m => if m ∈ words α d then B else 0
  have a : HasSum C ((words α d).card * B) := by
    have t : HasSum C (∑ i ∈ words α d, C i) := hasSum_sum_of_ne_finset_zero
      (fun i hi => by simp [C,hi])
    simpa [C] using t
  have g := a.add ((absolute X).1.hasSum.mul_left (r^d))
  have o (m) : r^deg m * ‖entry m X‖ ≤ C m + r^d * ‖entry m X‖ := by
    by_cases t : deg m ≤ d
    · rw [show C m = B from if_pos (inside_words m d t)]
      exact (b m).trans (le_add_of_nonneg_right (by positivity))
    have l : 0 ≤ C m := by unfold C; split <;> simp [u]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h e (le_of_not_ge t))
      (norm_nonneg _)).trans (le_add_of_nonneg_left l)
  have k : Summable (fun m => r^deg m * ‖entry m X‖) := Summable.of_nonneg_of_le
    (fun _ => by positivity) o g.summable
  refine (k.tsum_le_tsum o g.summable).trans (g.tsum_eq.trans_le ?_)
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast count_words α d) u)
    (mul_le_mul_of_nonneg_left (absolute X).2 (by positivity))

end
end YMCS.PeriodicCoefficient
