import CountsMass

/-!
# Thermal mass at every integer time on rectangles with both widths at most twice the time
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}

lemma dyadic_cover (p : 2 ≤ n) (a : n ≤ t) : ∃ i : ℕ, 2^i*n ≤ t ∧ t < 2*(2^i*n) := by
  induction t, a using Nat.le_induction with
  | base => exact ⟨0,by simp,by simp; omega⟩
  | succ m w ih =>
    obtain ⟨i,k,l⟩ := ih
    by_cases b : m+1 < 2*(2^i*n)
    · exact ⟨i,by omega,b⟩
    exact ⟨i+1,by rw [pow_succ',mul_assoc]; omega,by rw [pow_succ',mul_assoc]; omega⟩

lemma Ready.short (h : Ready β k r n M) (a : n ≤ t)
    (b : x ∈ Set.Icc n (2*t)) (c : y ∈ Set.Icc n (2*t)) :
    Lattice.error β k t x y ≤ log (r+1:ℝ) := by
  obtain ⟨i,g,v⟩ := dyadic_cover h.floor a
  have l : 2*t ≤ 2*size r*(2^i*n) := by
    have z := (show 2 ≤ r+1 by have := h.rank; omega).trans (size_hi r)
    exact (Nat.mul_le_mul_left _ v.le).trans
      (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 z))
  exact (Lattice.error_anti h.nn (h.floor.trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^i))) g k x y).trans
      (h.error_le ⟨b.1,b.2.trans l⟩ ⟨c.1,c.2.trans l⟩)

lemma Ready.square (h : Ready β k r n M) (a : n ≤ t)
    (b : x ∈ Set.Icc n (2*t)) (c : y ∈ Set.Icc n (2*t)) :
    Lattice.cost β k t x y ≤ 2*log (r+1:ℝ) :=
  (Lattice.cost_bounds h.nn (h.floor.trans a) k x y).2.trans
    (mul_le_mul_of_nonneg_left (h.short a b c) (by norm_num))

#print axioms dyadic_cover
#print axioms Ready.short
#print axioms Ready.square

end YMCS.Five.Exterior.Counts
