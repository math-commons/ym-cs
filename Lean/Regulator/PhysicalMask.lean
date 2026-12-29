import PatchLaw

namespace YMCS.OutputRow
open Finset Occurrence Masked RootSplit CountableRows Vertices MeasureTheory PatchLaw
noncomputable section

variable {ι α E : Type*} [LinearOrder ι] [Fintype ι] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (V : Input ι α E ℂ) (P : Parameters)

/-- On an unmarked row S is exactly the support in high triples. -/
def Physical := ∀ a, ∀ i ∈ V.S a, ∃ j, V.loc a j = i

def keep (A : Finset ι) (X : ι → E) (i : ι) :=
  if i ∈ A then Input.clip P (X i) else 0

omit [MeasurableSpace E] [Fintype ι] [BorelSpace E] in
lemma kept (A : Finset ι) (X : ι → E) (i : ι) : ‖keep P A X i‖ ≤ P.δ/P.t := by
  have h := div_pos (P.tp.trans_le P.td) P.tp
  unfold keep Input.clip
  split_ifs <;> first | assumption | simp [h.le]

omit [Fintype ι] [BorelSpace E] in
lemma erase (physical : Physical V) (A : Finset ι) (X : ι → E) (a : α) :
    V.term P (keep P A X) a = if V.S a ⊆ A then V.term P X a else 0 := by
  have e (i) : Input.clip P (keep P A X i) = keep P A X i := if_pos (kept P A X i)
  simp only [Input.term,e]
  split
  · next h => simp only [keep,if_pos (h (V.incl a _))]
  · next h =>
    obtain ⟨i,hi,ha⟩ := not_subset.mp h
    obtain ⟨j,rfl⟩ := physical a _ hi
    have z : V.coord a j 0 = 0 :=
      norm_le_zero_iff.mp ((V.unit a j 0).trans norm_zero.le)
    rw [prod_eq_zero (mem_univ j) (by simp [keep,ha,z]),mul_zero,zero_smul]

omit [BorelSpace E] in
theorem masked (physical : Physical V) (A : Finset ι) (v : α → ℂ) (X : ι → E) :
    exponent V P A v X = exponent V P univ v (keep P A X) := by
  apply tsum_congr
  intro i
  rw [if_pos (subset_univ _),erase V P physical]
  split <;> simp

end
end YMCS.OutputRow
