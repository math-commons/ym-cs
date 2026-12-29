import LoopMarkedPrice
import FinitePatch

/-!
# Removing the first occurrence incident on the frontier
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

open YMCS.Activities
variable {ι α : Type} [DecidableEq ι]
    (S : α → Finset ι) (m : α →₀ ℕ) (F : Finset ι)

def chargeable (a : α) : Prop := ∃ i ∈ F, i ∈ S a

lemma advancing (e : ∀ a, (S a).Nonempty) (h : Reached S m.support F)
    (u : m ≠ 0) : ∃ a ∈ m.support, chargeable S F a := by
  by_contra g
  push Not at g
  have cl : Closed S m.support F := fun a ha i hi hF =>
    False.elim (g a ha ⟨i,hF,hi⟩)
  obtain ⟨a,ha⟩ := Finsupp.support_nonempty_iff.mpr u
  obtain ⟨i,hi⟩ := e a
  exact g a ha ⟨i,h _ (Subset.refl _) cl (term_sub S ha hi),hi⟩

def takeOne (a : α) (m : α →₀ ℕ) := m - Finsupp.single a 1

lemma take_restore {a : α} (ha : a ∈ m.support) :
    Finsupp.single a 1 + takeOne a m = m :=
  add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)))

lemma take_smaller (a : α) : (takeOne a m).support ⊆ m.support := by
  intro i hi
  exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt ((Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp hi)).trans_le ((show takeOne a m ≤ m from tsub_le_self) i)))

lemma take_reached (h : Reached S m.support F) {a : α} (ha : a ∈ m.support) :
    Reached S (takeOne a m).support (F ∪ S a) := by
  intro B b c
  have y : Closed S m.support B := by
    intro j hj
    by_cases d : j = a
    · subst j
      exact fun _ _ _ => (union_subset_iff.mp b).2
    have u : j ∈ (takeOne a m).support := by
      rw [← take_restore m ha] at hj
      rcases mem_union.mp (Finsupp.support_add hj) with r|r
      · simp [d] at r
      exact r
    exact c j u
  intro i hi
  obtain ⟨j,hj,k⟩ := mem_sites.mp hi
  exact h B (union_subset_iff.mp b).1 y (term_sub S (take_smaller m a hj) k)

lemma take_cost {a : α} (ha : a ∈ m.support) (w : α → ℝ) :
    amount w m = w a * amount w (takeOne a m) := by
  exact (congrArg (amount w) (take_restore m ha)).symm.trans
    (by rw [amount_add,amount_unit])

#print axioms advancing
#print axioms take_restore
#print axioms take_smaller
#print axioms take_reached
#print axioms take_cost
end YMCS.Torus.WilsonLoop.Marked.High
