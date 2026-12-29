import LoopStepSpectrumWeight
/-!
# The sharp negative Sobolev threshold from dyadic contact asymptotics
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

lemma shifted (x a t : ℝ) : damping a t (1+x) = Real.exp (-t)*damping a t x := by
  rw [damping,damping,mul_left_comm,← Real.exp_add]
  congr 2
  ring

lemma shifted_limit
    (m : Tendsto (fun n => ∫ z, damping a (step n) (y z) ∂μ) atTop (𝓝 c)) :
    Tendsto (fun n => ∫ z, damping a (step n) (1+y z) ∂μ) atTop (𝓝 c) := by
  have hm := step_zero.neg.rexp.mul m
  simp_rw [shifted,integral_const_mul]
  simpa using hm

lemma scales (hs : 0 ≤ s) (b : ∀ z, 0 ≤ y z) (w : Measurable y) :
    Integrable (fun z => (1+(y z)^2)^(-s)) μ ↔
      Integrable (fun z => (1+y z)^(-(2*s))) μ := by
  constructor
  · intro t
    refine t.mono' ((measurable_const.add w).pow measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    have p := b z
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (1+y z)^(-(2*s)))]
    exact below p hs
  · intro t
    refine (t.const_mul ((2:ℝ)^s)).mono'
      ((measurable_const.add (w.pow_const 2)).pow measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (1+(y z)^2)^(-s))]
    exact above (b z) hs

theorem energy_threshold (hs : 0 ≤ s) (p : 0 < a) (q : a ≤ 1) (c₀ : 0 < c)
    (b : ∀ z, 0 ≤ y z) (w : Measurable y)
    (v : ∀ n, Integrable (fun z => damping a (step n) (y z)) μ)
    (m : Tendsto (fun n => ∫ z, damping a (step n) (y z) ∂μ) atTop (𝓝 c)) :
    Integrable (fun z => (1+(y z)^2)^(-s)) μ ↔ a/2 < s := by
  rw [scales hs b w]
  have u (n : ℕ) : Integrable (fun z => damping a (step n) (1+y z)) μ := by
    simp_rw [shifted]
    exact (v n).const_mul _
  rw [threshold p q c₀ (fun z => le_add_of_nonneg_right (b z))
    (measurable_const.add w) u (shifted_limit m)]
  constructor <;> intro h <;> linarith

end Spectral
end Step

#print axioms Step.Spectral.shifted
#print axioms Step.Spectral.shifted_limit
#print axioms Step.Spectral.scales
#print axioms Step.Spectral.energy_threshold

end YMCS.Torus.WilsonLoop.Time
