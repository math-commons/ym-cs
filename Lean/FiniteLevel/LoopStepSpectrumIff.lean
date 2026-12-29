import LoopStepSpectrumSum
/-!
# Sharp negative-power threshold for spectral coefficients of Wilson insertions
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Spectral
open Real

variable {a s : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → ℝ}

variable {c : ℝ}

theorem sufficient (p : 0 < a) (r : a < s) (c₀ : 0 < c) (b : ∀ z, 1 ≤ y z)
    (w : Measurable y)
    (v : ∀ n, Integrable (fun z => damping a (step n) (y z)) μ)
    (mass : Tendsto (fun n => ∫ z, damping a (step n) (y z) ∂μ) atTop (𝓝 c)) :
    Integrable (fun z => (y z)^(-s)) μ := by
  have ps := p.trans r
  have u (n : ℕ) : Integrable (fun z => damping s (step n) (y z)) μ := by
    simp_rw [splitting s a]
    exact (v n).const_mul _
  obtain ⟨n,hn⟩ := (mass.eventually (lt_mem_nhds c₀)).exists
  have h : 0 < ∫ z, damping s (step n) (y z) ∂μ := by
    simp_rw [splitting s a,integral_const_mul]
    exact mul_pos (rpow_pos_of_pos (step_pos _) _) hn
  have j := positive_tsum u (fun i z => (damp_pos _ _ _).le) (comparison r mass) h
  refine (j.const_mul (Real.exp 2)).mono' ((w.pow measurable_const).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
  have pn : 0 ≤ y z := zero_le_one.trans (b z)
  rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg pn _)]
  exact majorant ps (b z)

theorem threshold (p : 0 < a) (q : a ≤ 1) (c₀ : 0 < c) (b : ∀ z, 1 ≤ y z)
    (w : Measurable y)
    (v : ∀ n, Integrable (fun z => damping a (step n) (y z)) μ)
    (mass : Tendsto (fun n => ∫ z, damping a (step n) (y z) ∂μ) atTop (𝓝 c)) :
    Integrable (fun z => (y z)^(-s)) μ ↔ a < s :=
  ⟨necessary p q c₀.ne' b (fun n => (v n).aestronglyMeasurable) mass,
   fun r => sufficient p r c₀ b w v mass⟩

end Spectral
end Step

#print axioms Step.Spectral.sufficient
#print axioms Step.Spectral.threshold

end YMCS.Torus.WilsonLoop.Time
