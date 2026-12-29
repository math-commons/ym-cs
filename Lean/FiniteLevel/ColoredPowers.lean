import IntegerPowers
/-!
# Positive sums sorted with their sector labels
Use the same order at every integer power. Ties are resolved by any one
of the finite sorting permutations.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Partition
open ShortTrace
variable {q : ℕ} {Z : ℕ → ℝ} {A : Fin q → ℕ → ℝ}

def cellSum (T : ℕ → Fin q) (w : ℕ → ℝ) (s : Fin q) (n : ℕ) :=
  ∑' i, if T i = s then w i ^ n else 0

structure Tagged (A : Fin q → ℕ → ℝ) (X : ℕ → ℝ) (T : ℕ → Fin q) : Prop where
  sort : Padded (fun n => ∑ s, A s n) X
  detail : ∀ s n, 0 < n → cellSum T X s n = A s n

lemma cell_summable {w : ℕ → ℝ} (T : ℕ → Fin q) (s : Fin q)
    (h : Summable w) : Summable (fun i => if T i = s then w i else 0) := by
  have e : (fun i => if T i = s then w i else 0) = {i | T i = s}.indicator w := by
    funext i
    simp [Set.indicator]
  rw [e]
  exact h.indicator _

lemma cell_total (T : ℕ → Fin q) {w : ℕ → ℝ} {n : ℕ}
    (h : Padded Z w) (p : 0 < n) : ∑ s, cellSum T w s n = Z n := by
  have u := h.2.2 n p
  unfold cellSum
  rw [← Summable.tsum_finsetSum (fun s _ => cell_summable T s u.summable)]
  simpa using u.tsum_eq

lemma sort_colors [NeZero q] (a : ∀ s, PositiveSum (A s)) :
    ∃ X T, Tagged A X T := by
  choose α b w nn r using a
  let I := Σ i, α i
  let v : I → ℝ := fun i => w i.1 i.2
  let t := (Fintype.equivFin I).symm
  let g := Tuple.sort (fun i => -v (t i))
  let e := g.trans t
  let p : Fin (Fintype.card I) → ℝ := fun i => v (e i)
  let T : ℕ → Fin q := fun j =>
    if h : j < Fintype.card I then (e ⟨j,h⟩).1 else 0
  have pos (i : I) : 0 ≤ v i := nn _ _
  have y (n : ℕ) (h : 0 < n) :
      HasSum (fun j => ShortTrace.pad p j ^ n) (∑ s, A s n) := by
    have eq : ∑ s, A s n = ∑ i : I, v i^n := by
      rw [Fintype.sum_sigma]
      exact sum_congr rfl fun i _ => r i n h
    rw [eq,← Equiv.sum_comp e (fun i => v i^n)]
    exact pad_sum p h
  refine ⟨ShortTrace.pad p,T,⟨?_,pad_down (fun i => pos (e i)) ?_,y⟩,?_⟩
  · intro i
    unfold ShortTrace.pad
    split
    · exact pos _
    exact le_rfl
  · intro i j h
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -v (t i)) h)
  intro s n h
  have drop (i : ℕ) (a : i ∉ range (Fintype.card I)) :
      (if T i = s then ShortTrace.pad p i ^ n else 0) = 0 := by
    simp [ShortTrace.pad,show ¬ i < Fintype.card I from fun u => a (mem_range.mpr u),h.ne']
  rw [cellSum,tsum_eq_sum drop,← Fin.sum_univ_eq_sum_range]
  have link : (∑ i : I, if i.1 = s then v i^n else 0) = A s n := by
    rw [Fintype.sum_sigma,r s n h]
    simp [v]
  rw [← Equiv.sum_comp e (fun i => if i.1 = s then v i^n else 0)] at link
  simpa only [T,ShortTrace.pad,Fin.isLt,dif_pos,Fin.eta,p] using link

end Partition

#print axioms Partition.cell_summable
#print axioms Partition.cell_total
#print axioms Partition.sort_colors

end FiveBox
end YMCS.Marked.FiniteLevel
