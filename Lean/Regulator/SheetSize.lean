import SheetFiber
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned Conditioning
namespace Sheets

variable {I J K : Type} [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype K] [Nonempty K]

omit [DecidableEq I] in
lemma of_split {proj : I → J} (e : I ≃ J × K) (h : ∀ i, (e i).1 = proj i) :
    Degree proj (Fintype.card K) := by
  refine ⟨Fintype.card_pos,fun i => ?_⟩
  let u : ↥(fiber proj i) ≃ K := {
    toFun x := (e x).2
    invFun k := ⟨e.symm (proj i,k),(in_fiber _ _).mpr (by rw [← h,e.apply_symm_apply])⟩
    left_inv x := by
      apply Subtype.ext
      apply e.injective
      change e (e.symm _) = _
      rw [e.apply_symm_apply,← (in_fiber _ _).mp x.property,← h]
    right_inv k := by
      change (e (e.symm _)).2 = _
      rw [e.apply_symm_apply] }
  simpa using Fintype.card_congr u

end Sheets
end YMCS.Gibbs
end
