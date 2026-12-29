import LoopMarkedPhysical

/-!
# High-variable change with unchanged slot variables at full radius

At changed variables a small row is enough. Exactly unchanged sources need
only the unit bound, so there is no loss per color or repeated traversal.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution
open YMCS.AbsoluteComposition Metric
variable {X J Y : Type} [PseudoMetricSpace Y] [Finite Y]
    (p : J → Y) {r : ℝ} (hr : 0 ≤ r)
    (b : X → Y) (S T : X → Series J)
    {ξ : ℝ} (hξ : 0 ≤ ξ)

structure Budget (ξ : ℝ) : Prop where
  full : ∀ i, cost (w p hr {b i}) (S i) ≤ 1
  still : ∀ i, cost (w p hr {b i}) (T i) ≤ 1
  reserve : ∀ i, cost (w p hr {b i}) (S i - T i) ≤
    ξ * (1 - cost (w p hr {b i}) (S i))

include hξ
theorem Budget.product (d : Budget p hr b S T ξ) (z : ℂ) (V : Set Y)
    (K : Finset X) (h : ∀ i ∈ K, b i ∈ V) :
    cost (w p hr V) (atom 0 z * ∏ i ∈ K, S i - atom 0 z * ∏ i ∈ K, T i) ≤
      Real.exp (r * diam V) * ‖z‖ * ξ := by
  induction K using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,sub_self,zeroCost]; positivity
  | @insert i K hi ih =>
    have old := ih fun j m => h j (mem_insert_of_mem m)
    have other := RowSubstitution.term p hr V b T z K
      (fun j m => h j (mem_insert_of_mem m)) (fun j _ => d.still j)
    have split : atom 0 z * ∏ j ∈ insert i K, S j - atom 0 z * ∏ j ∈ insert i K, T j =
        (atom 0 z * ∏ j ∈ K, S j - atom 0 z * ∏ j ∈ K, T j) * S i +
          (atom 0 z * ∏ j ∈ K, T j) * (S i - T i) := by
      rw [prod_insert hi,prod_insert hi]
      ring
    rw [split]
    have u := h i (mem_insert_self _ _)
    refine (addCost _ _ _).trans ?_
    refine (add_le_add ((RowSubstitution.attach p hr u _ _).trans
      (mul_le_mul_of_nonneg_right old (nonneg _ _)))
      ((RowSubstitution.attach p hr u _ _).trans
      (mul_le_mul other (d.reserve i) (nonneg _ _) (by positivity)))).trans_eq ?_
    ring

theorem Budget.block_change (d : Budget p hr b S T ξ) (F : Series X) (V : Set Y)
    (n : X →₀ ℕ) :
    cost (w p hr V) (block F S n - block F T n) ≤
      Real.exp (r * diam (V ∪ b '' (n.support : Set X))) * ‖entry n F‖ * ξ := by
  let K := V ∪ b '' (n.support : Set X)
  let z := fun i : Σ _ : X, ℕ => b i.1
  have u : Budget p hr z (fun i => S i.1) (fun i => T i.1) ξ :=
    ⟨fun i => d.full i.1,fun i => d.still i.1,fun i => d.reserve i.1⟩
  exact (forget p hr (Set.subset_union_left (t:=b '' (n.support : Set X))) _).trans
    (Budget.product p hr z _ _ hξ u (entry n F) K (slots n) (fun i hi =>
      Or.inr ⟨i.1,(mem_sigma.mp hi).1,rfl⟩))

theorem Budget.substitute (d : Budget p hr b S T ξ) (F : Series X) (V : Set Y) :
    cost (w p hr V) (subst F S - subst F T) ≤
      cost (w b hr V) F * ξ := by
  have u := (controls p hr Set.univ b F S (fun _ => Set.mem_univ _) d.full).1
  have v := (controls p hr Set.univ b F T (fun _ => Set.mem_univ _) d.still).1
  exact sumLimit _ (u.hasSum.sub v.hasSum) ((SpatialCost.converges (w b hr V) F).hasSum.mul_right ξ)
    (fun _ => mul_nonneg (mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _)) hξ)
    (Budget.block_change p hr b S T hξ d F V)

omit hξ in
theorem Budget.of_unchanged (a : ∀ i,
    (S i = T i ∧ cost (w p hr {b i}) (S i) ≤ 1) ∨
    (cost (w p hr {b i}) (S i) ≤ 1/2 ∧ cost (w p hr {b i}) (T i) ≤ 1 ∧
      cost (w p hr {b i}) (S i - T i) ≤ ξ)) (v : 0 ≤ ξ) :
    Budget p hr b S T (2*ξ) := by
  refine ⟨?_,?_,?_⟩ <;> intro i
  · rcases a i with h|h
    exact h.2
    exact h.1.trans (by norm_num)
  · rcases a i with h|h
    rw [← h.1]
    exact h.2
    exact h.2.1
  · rcases a i with h|h
    · rw [h.1,sub_self,zeroCost,← h.1]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr h.2)
    · exact h.2.2.trans (by nlinarith [mul_le_mul_of_nonneg_left h.1 v])

#print axioms Budget.product
#print axioms Budget.block_change
#print axioms Budget.substitute
#print axioms Budget.of_unchanged
end YMCS.Torus.WilsonLoop.Marked
