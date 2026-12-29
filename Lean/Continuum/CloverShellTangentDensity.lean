import CloverShellTangentCompare
/-! After clipping, a full countable high-mode series is within the uniform cylinder estimate. -/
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

open ProbabilityTheory
theorem close_field [Countable α] [IsProbabilityMeasure μ] (h : Row V P)
    (a : amplitude P ≤ 1/8) (ind : iIndepFun (fun i (X : ι → E) => X i) μ) :
    Close μ (field V P univ) (amplitude P) := by
  obtain ⟨z,e⟩ := signed_product V P h a ind
  have m := model_at V P h a ind
  obtain ⟨_,t⟩ := m.localAt univ
  refine ⟨z,t.integrable,?_,fun u => e u⟩
  intro S p f u
  simpa only [inter_univ] using m.bound (by linarith) univ u

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] (ν : Measure E) [ν.IsAddHaarMeasure]
theorem close_product [Countable α] (h : Row V P) (a : amplitude P ≤ 1/8) :
    Close (YMCS.Conditioned.product ν (P.δ/P.t)) (field V P univ) (amplitude P) := by
  letI := YMCS.Conditioned.prob ν (div_pos (P.tp.trans_le P.td) P.tp)
  unfold YMCS.Conditioned.product
  exact close_field V P h a (iIndepFun_pi
    (μ := fun _ : ι => YMCS.Conditioned.law ν (P.δ/P.t)) (X := fun _ => id)
      (fun _ => aemeasurable_id))

end YMCS.Marked.Patch
end
