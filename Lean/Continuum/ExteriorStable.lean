import FiveFit
/-! Stable extrapolation of signed exponential sums. Removing one node by a
first difference avoids division by node spacings and does not need distinctness. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {ι : Type}

def atoms (s : Finset ι) (a z : ι → ℝ) (n : ℕ) : ℝ := ∑ i ∈ s, a i * z i ^ n

theorem extrapolate (s : Finset ι) (a z : ι → ℝ) (hz : ∀ i ∈ s, |z i| ≤ 1)
    (he : 0 ≤ ε) (seed : ∀ j < s.card, |atoms s a z j| ≤ ε) (n : ℕ) :
    |atoms s a z n| ≤ 3^n * ε := by
  classical
  induction n generalizing s a ε with
  | zero =>
    rw [pow_zero,one_mul]
    rcases s.eq_empty_or_nonempty with e|h
    · simpa [atoms,e] using he
    exact seed 0 (card_pos.mpr h)
  | succ n ih =>
    rcases s.eq_empty_or_nonempty with e|h
    · simp only [e,atoms,sum_empty,abs_zero]
      positivity
    obtain ⟨i,hi⟩ := h
    let b := fun j => a j * (z j - z i)
    have d (m : ℕ) : atoms (s.erase i) b z m =
        atoms s a z (m+1) - z i * atoms s a z m := by
      unfold atoms
      have rem : (∑ j ∈ s.erase i, b j * z j^m) = ∑ j ∈ s, b j * z j^m := by
        conv_rhs => rw [← add_sum_erase _ _ hi]
        simp [b]
      rw [rem]
      unfold b
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_succ]
      ring
    have drop (m : ℕ) : |z i * atoms s a z m| ≤ |atoms s a z m| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hz i hi)
    have small (m : ℕ) (hm : m < (s.erase i).card) : |atoms (s.erase i) b z m| ≤ 2*ε := by
      rw [card_erase_of_mem hi] at hm
      rw [d]
      exact (abs_sub _ _).trans (by
        linarith [seed (m+1) (by omega),seed m (by omega),drop m])
    have lo := ih (s.erase i) b (fun j h => hz _ (mem_of_mem_erase h))
      (show 0 ≤ 2*ε by positivity) small
    have u := (drop n).trans (ih s a hz he seed)
    rw [pow_succ,show atoms s a z (n+1) =
        atoms (s.erase i) b z n + z i * atoms s a z n from (sub_eq_iff_eq_add.mp (d n).symm)]
    exact (abs_add_le _ _).trans (by linarith)

end Exterior
end YMCS.Five
end
