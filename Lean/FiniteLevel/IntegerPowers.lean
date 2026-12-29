import OrdinaryExchange
/-!
# Identification from integer powers starting at two
A decreasing nonnegative list is determined by the powers from two onward.
The limiting first moment will come from the known ordinary Wilson spectrum.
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
variable {X Y Z : ℕ → ℝ} {m j : ℕ}

structure AfterTwo (Z X : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ X i
  order : Antitone X
  powers : ∀ n, 2 ≤ n → HasSum (fun i => X i ^ n) (Z n)

lemma of_padded (h : ShortTrace.Padded Z X) : AfterTwo Z X :=
  ⟨h.1,h.2.1,fun n e => h.2.2 n (by omega)⟩

def rest (X : ℕ → ℝ) (j n : ℕ) := ∑' i, X (i+j) ^ n

lemma AfterTwo.tail (a : AfterTwo Z X) (j : ℕ) (p : 2 ≤ m) :
    Summable (fun i => X (i+j) ^ m) :=
  (summable_nat_add_iff j).mpr (a.powers m p).summable

lemma AfterTwo.eq_rest (a : AfterTwo Z X) (b : AfterTwo Z Y)
    (h : ∀ i < j, X i = Y i) (p : 2 ≤ m) : rest X j m = rest Y j m := by
  have e := (a.powers m p).summable.sum_add_tsum_nat_add j
  have f := (b.powers m p).summable.sum_add_tsum_nat_add j
  rw [(a.powers m p).tsum_eq] at e
  rw [(b.powers m p).tsum_eq] at f
  have g : ∑ i ∈ range j, X i^m = ∑ i ∈ range j, Y i^m :=
    sum_congr rfl fun i p => by rw [h i (mem_range.mp p)]
  rw [g] at e
  exact add_left_cancel (e.trans f.symm)

lemma AfterTwo.bottom (a : AfterTwo Z X) (j : ℕ) (p : 2 ≤ m) :
    X j ^ m ≤ rest X j m := by
  simpa [rest] using (a.tail j p).le_tsum 0 (fun i _ => pow_nonneg (a.nn _) _)

lemma AfterTwo.ceiling (a : AfterTwo Z X) (j n : ℕ) :
    rest X j (n+2) ≤ X j^n * rest X j 2 := by
  unfold rest
  rw [← tsum_mul_left]
  refine (a.tail j (by omega : 2 ≤ n+2)).tsum_le_tsum ?_
    ((a.tail j le_rfl).mul_left _)
  intro i
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (a.nn _) (a.order (Nat.le_add_left j i)) _) (sq_nonneg _)

lemma eventually_smaller {x y : ℝ} (p : 0 ≤ x) (q : x < y) (B : ℝ) :
    ∃ n : ℕ, x^n * B < y^(n+2) := by
  have l := p.trans_lt q
  have s := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg p l.le)
    ((div_lt_one l).mpr q)
  have t := s.mul_const B
  rw [zero_mul] at t
  obtain ⟨n,w⟩ := (t.eventually (gt_mem_nhds (pow_pos l 2))).exists
  rw [div_pow,div_mul_eq_mul_div,div_lt_iff₀ (pow_pos l _)] at w
  exact ⟨n,by rw [pow_add,mul_comm (y^n)]; exact w⟩

lemma AfterTwo.compare (a : AfterTwo Z X) (b : AfterTwo Z Y)
    (p : ∀ i < j, X i = Y i) : X j ≤ Y j := by
  by_contra! q
  obtain ⟨n,h⟩ := eventually_smaller (b.nn j) q (rest Y j 2)
  have y := a.bottom j (by omega : 2 ≤ n+2)
  rw [a.eq_rest b p (by omega)] at y
  exact h.not_ge (y.trans (b.ceiling j n))

theorem AfterTwo.unique (a : AfterTwo Z X) (b : AfterTwo Z Y) : X = Y := by
  funext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    exact le_antisymm (a.compare b ih) (b.compare a fun i u => (ih i u).symm)

end Partition

#print axioms Partition.of_padded
#print axioms Partition.AfterTwo.tail
#print axioms Partition.AfterTwo.eq_rest
#print axioms Partition.AfterTwo.bottom
#print axioms Partition.AfterTwo.ceiling
#print axioms Partition.eventually_smaller
#print axioms Partition.AfterTwo.compare
#print axioms Partition.AfterTwo.unique

end FiveBox
end YMCS.Marked.FiniteLevel
