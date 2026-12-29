import CloverShellTangentSeries
/-! A cylinder off the active set factors exactly, even for complex weights. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

open ProbabilityTheory
variable [Fintype ι] [Zero E]

omit [Fintype ι] [LinearOrder ι] in
lemma Local.restrict (a : Local S p f) :
    ∃ h : (↥S → E) → ℂ, Measurable h ∧ h ∘ S.restrict = f := by
  let fill : (↥S → E) → (ι → E) := fun U i => if b : i ∈ S then U ⟨i,b⟩ else 0
  have m : Measurable fill := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases b : i ∈ S
    · simp only [fill,dif_pos b]; exact measurable_pi_apply _
    simp only [fill,dif_neg b]; exact measurable_const
  refine ⟨f ∘ fill,a.meas.comp m,?_⟩
  funext x
  apply a.depends
  intro i e
  simp [fill,e]

variable [IsProbabilityMeasure μ]
omit [Fintype ι] [LinearOrder ι] in
lemma apart (ind : iIndepFun (fun i (X : ι → E) => X i) μ)
    (w : Local A M W) (t : Local S p f) (e : Disjoint A S) :
    (∫ x, W x * f x ∂μ) = (∫ x, W x ∂μ) * ∫ x, f x ∂μ := by
  have i : IndepFun W f μ := by
    obtain ⟨F,h,r⟩ := w.restrict
    obtain ⟨G,k,z⟩ := t.restrict
    rw [← r,← z]
    exact (iIndepFun.indepFun_finset _ _ e ind measurable_pi_apply).comp h k
  exact i.integral_bilin w.integrable t.integrable (ContinuousLinearMap.mul ℝ ℂ)

end YMCS.Marked.Patch
end
