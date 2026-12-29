import LoopMarkedAllowance

/-!
# Summing the full product price of rooted multisets uniformly in volume
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

open YMCS.Curvature.Jet
variable {α ι E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input ι α E ℂ) (P : Parameters)
    (m : α →₀ ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)

open YMCS.Activities
variable [LinearOrder ι] (F : Finset ι) (M : Finset (α →₀ ℕ))

omit [LinearOrder ι] in
lemma empty_bound (h : ∀ m ∈ M, highOrder V m = 0) :
    ∑ m ∈ M, amount (V.charge P) m ≤ 1 := by
  have y : M ⊆ {0} := by
    intro m hm
    rw [mem_singleton]
    by_contra z
    exact Nat.not_succ_le_zero _ ((tally_nonzero z).trans ((tally_le V m).trans_eq (h _ hm)))
  refine (sum_le_sum_of_subset_of_nonneg y (fun _ _ _ => amount_pos _ (V.charge_nn P) _)).trans_eq ?_
  simp [amount]

lemma remainder_front (g : ∀ m ∈ M, Reached V.S m.support F) (a : α) :
    ∀ m ∈ smaller M a, Reached V.S m.support (F ∪ V.S a) := by
  intro m hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  obtain ⟨x,y⟩ := mem_filter.mp hi
  exact take_reached V.S _ F (g _ x) y

omit [LinearOrder ι] in
lemma remainder_order {n : ℕ} (h : ∀ m ∈ M, highOrder V m = n) (a : α) :
    ∀ m ∈ smaller M a, highOrder V m = n - V.p a := by
  intro m hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  obtain ⟨x,y⟩ := mem_filter.mp hi
  rw [← h _ x,← take_order V _ y,add_tsub_cancel_left]

theorem connected_sum (row : Row V P) {N : ℕ} (hN : 0 < N) (n : ℕ) (hn : n ≤ N)
    (h : ∀ m ∈ M, highOrder V m = n) (g : ∀ m ∈ M, Reached V.S m.support F) :
    (∑ m ∈ M, amount (V.charge P) m) ≤ allowance P N F n := by
  induction n using Nat.strong_induction_on generalizing F M with
  | h n ih =>
    cases n with
    | zero => simpa [allowance] using empty_bound V P M h
    | succ k =>
      have a : ∀ m ∈ M, m ≠ 0 := by
        intro m hm e
        have z := h m hm
        simp [e,highOrder] at z
      have r := all_first V P F M a g
      refine r.trans ?_
      refine le_trans ?_ (advance P N F hN k)
      have p := zero_lt_one.trans_le P.hc
      have q : 0 ≤ allowance P N F k := by unfold allowance; positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (available V P F M row) q)
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      have d := V.pos i
      have e : k+1-V.p i ≤ k := by omega
      have f := ih (k+1-V.p i) (Nat.lt_succ_of_le e) (F ∪ V.S i) (smaller M i)
        (by omega) (remainder_order V M h i) (remainder_front V F M g i)
      rw [smaller_cost]
      exact (mul_le_mul_of_nonneg_left (f.trans (after_one P N F hN (V.S i) e hn))
        (V.charge_nn P i)).trans_eq (by ring)

#print axioms empty_bound
#print axioms remainder_front
#print axioms remainder_order
#print axioms connected_sum
end YMCS.Torus.WilsonLoop.Marked.High
