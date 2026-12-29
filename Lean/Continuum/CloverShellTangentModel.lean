import CloverShellTangentInteraction
/-! Establish the small-interaction hypothesis for the real series alphabet of the signed high integral. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

open YMCS.Vertices YMCS.CountableRows
variable {α : Type*} [Fintype ι] [NormedAddCommGroup E] [BorelSpace E]
    (V : Input ι α E ℂ) (P : Parameters)

lemma erase_field (h : Row V P) (A : Finset ι) (i : ι) (x : ι → E) :
    field V P A x = field V P (A.erase i) x *
      ((Complex.exp (∑' a, incident V P A i a x) - 1) + 1) := by
  have e (a) : incident V P A i a x = slot V P A x a - slot V P (A.erase i) x a := by
    simp only [incident,slot,subset_erase]
    by_cases k : i ∈ V.S a <;> by_cases u : V.S a ⊆ A <;> simp [k,u]
  simp only [field,e,(slot_sum V P h _ x).tsum_sub (slot_sum V P h _ x),
    sub_add_cancel,← Complex.exp_add,add_sub_cancel]

omit [Fintype ι] [BorelSpace E] in
lemma field_empty : field V P ∅ = 1 := by
  funext X
  have q (a) : ¬ V.S a ⊆ ∅ := fun e => notMem_empty _ (e (V.incl a ⟨0,V.count a⟩))
  simp [field,slot,q]

open ProbabilityTheory
theorem make [Countable α] (h : Row V P) (u : P.C * factor P ≤ 1/2)
    (ind : iIndepFun (fun i (X : ι → E) => X i) μ) :
    Model μ (field V P) (2*(P.C * factor P)) := by
  refine ⟨ind,field_empty V P,field_local V P h,?_⟩
  intro A i _
  exact ⟨_,(incident_sum V P h A i).gain u,erase_field V P h A i⟩

end YMCS.Marked.Patch
end
