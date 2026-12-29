import WilsonSpaceCommuteDomain
/-!
# Two analytic continuations of a single real increment
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)

open scoped ENNReal
variable {s t θ : ℝ} {p q : ℕ}

variable {A : E ≃ₗᵢ[ℂ] E}


lemma straight_re : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · simpa using (Complex.continuous_ofReal.continuousWithinAt
      (x:=0) (s:={(0:ℝ)}ᶜ)).tendsto
  filter_upwards [self_mem_nhdsWithin] with t h
  simpa using h

include u

lemma second_analytic (s t : Date) (q : ℕ) (x : E) :
    AnalyticOnNhd ℂ (fun z => ⟪x,A (state φ q (position t.val + z))⟫_ℂ) (tube s t) := by
  have h : AnalyticOnNhd ℂ (fun z => position t.val + z) (tube s t) :=
    analyticOnNhd_const.add analyticOnNhd_id
  have l := (u.weak q (A.symm x)).comp h (fun _ e => (tube_zone s t e).2)
  simpa only [Function.comp_def,LinearIsometryEquiv.inner_map_eq_flip,
    LinearIsometryEquiv.symm_symm] using l

lemma first_analytic (s t : Date) (p : ℕ) (x : E) :
    AnalyticOnNhd ℂ (fun z => ⟪state φ p (position s.val + conj z),x⟫_ℂ) (tube s t) := by
  let C := fun z => ⟪x,state φ p (position s.val + z)⟫_ℂ
  have a : AnalyticOnNhd ℂ (fun z => position s.val + z) (tube s t) :=
    analyticOnNhd_const.add analyticOnNhd_id
  have b : AnalyticOnNhd ℂ C (tube s t) :=
    (u.weak p x).comp a (fun _ e => (tube_zone s t e).1)
  have r : DifferentiableOn ℂ (conj ∘ C ∘ conj) (tube s t) := by
    intro z h
    exact (differentiableAt_conj_conj_iff.mpr
      (b.differentiableOn.differentiableAt ((tube_open _ _).mem_nhds (tube_conj _ _ h)))).differentiableWithinAt
  simpa only [Function.comp_def,C,inner_conj_symm] using r.analyticOnNhd (tube_open s t)

#print axioms straight_re
#print axioms second_analytic
#print axioms first_analytic
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
