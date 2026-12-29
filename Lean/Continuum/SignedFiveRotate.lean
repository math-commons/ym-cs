import SignedFiveBalance
/-! Rotate the cut to a position that supports every suffix without wrapping. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {ι : Type} {S A B : Finset ι} {u : ι → ℕ} {w s d y a b n j : ℕ}

lemma direct_suffix (S : Finset ι) (u : ι → ℕ) (s j y : ℕ) :
    (late S (fun i => turnAt s j (u i)) y).card ≤
      (early S u j).card + (late S u (j+y)).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x b
  obtain ⟨v,t⟩ := mem_filter.mp b
  change y ≤ turnAt s j (u x) at t
  by_cases g : j ≤ u x
  · rw [turnAt,if_pos g] at t
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨v,by omega⟩))
  exact mem_union.mpr (.inl (mem_filter.mpr ⟨v,by omega⟩))

lemma wrapped_suffix (v₀ : j ≤ s) (p : ∀ i ∈ S, u i < s) (q : s < j+y) (h : y < s) :
    (late S (fun i => turnAt s j (u i)) y).card + (early S u (j+y-s)).card ≤
      (early S u j).card := by
  let A := late S (fun i => turnAt s j (u i)) y
  let B := early S u (j+y-s)
  have e (x : ι) (a : x ∈ A) : x ∈ S ∧ u x < j ∧ j+y-s ≤ u x := by
    obtain ⟨v,t⟩ := mem_filter.mp a
    have l := p x v
    refine ⟨v,?_⟩
    change y ≤ turnAt s j (u x) at t
    unfold turnAt at t
    split at t <;> omega
  have d : Disjoint A B := disjoint_left.mpr fun x a b =>
    not_lt_of_ge (e _ a).2.2 (mem_filter.mp b).2
  rw [← card_union_of_disjoint d]
  apply card_le_card
  intro x a
  rcases mem_union.mp a with v | v
  · exact mem_filter.mpr ⟨(e _ v).1,(e _ v).2.1⟩
  obtain ⟨b,c⟩ := mem_filter.mp v
  exact mem_filter.mpr ⟨b,by omega⟩

end YMCS.Marked.Shell.LocalPhase
end
