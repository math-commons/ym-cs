import LoopStepFrequencyCut
/-!
# From compact spectral tests and exact norm convergence to bounded phases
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

namespace Frequency

variable {ι : Type*} {l : Filter ι} {μ : ι → Measure PhasePlane} {ν : Measure PhasePlane}
    [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]

/-- For a spatially smeared test the last line is norm convergence. -/
structure Exact (l : Filter ι) (μ : ι → Measure PhasePlane) (ν : Measure PhasePlane) : Prop where
  vague : ∀ g : PhasePlane → ℂ, Continuous g → HasCompactSupport g →
    Tendsto (fun i => ∫ x, g x ∂μ i) l (𝓝 (∫ x, g x ∂ν))
  mass : Tendsto (fun i => (μ i).real Set.univ) l (𝓝 (ν.real Set.univ))

namespace Exact
variable (h : Exact l μ ν)
include h

theorem tail (w : Cut) : Tendsto (fun i => w.tail (μ i)) l (𝓝 (w.tail ν)) := by
  have u : HasCompactSupport (fun x => (w.ρ x:ℂ)) :=
    w.support.comp_left (g:=Complex.ofReal) Complex.ofReal_zero
  have c : Continuous (fun x => (w.ρ x:ℂ)) := Complex.continuous_ofReal.comp w.cont
  have q := Complex.continuous_re.continuousAt.tendsto.comp (h.vague _ c u)
  have r (σ : Measure PhasePlane) [IsFiniteMeasure σ] :
      (∫ x, (w.ρ x:ℂ) ∂σ).re = ∫ x, w.ρ x ∂σ := by
    exact (integral_re (c.integrable_of_hasCompactSupport u)).symm
  simp only [Function.comp_def,r] at q
  simp only [Cut.expression]
  exact h.mass.sub q

theorem phase {f : PhasePlane → ℂ} (c : Continuous f) (b : ∀ x, ‖f x‖ ≤ 1) :
    Tendsto (fun i => ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  obtain ⟨w,r⟩ := carve ν (by positivity : 0 < ε/3)
  have v : HasCompactSupport (fun x => (w.ρ x:ℂ) * f x) :=
    (w.support.comp_left (g:=Complex.ofReal) Complex.ofReal_zero).mul_right (f':=f)
  have cv : Continuous (fun x => (w.ρ x:ℂ) * f x) :=
    (Complex.continuous_ofReal.comp w.cont).mul c
  filter_upwards [(h.tail w).eventually (gt_mem_nhds r),
    Metric.tendsto_nhds.mp (h.vague _ cv v) (ε/3) (by positivity)] with i m t
  refine lt_of_le_of_lt (dist_triangle4 _ (∫ x, (w.ρ x:ℂ) * f x ∂μ i)
    (∫ x, (w.ρ x:ℂ) * f x ∂ν) _) ?_
  have g := (w.phase ν c b).trans_lt r
  have j := (w.phase (μ i) c b).trans_lt m
  rw [dist_comm _ (∫ x, f x ∂ν)]
  simp only [dist_eq_norm] at t ⊢
  linarith

end Exact
end Frequency

end Step

#print axioms Step.Frequency.Exact.tail
#print axioms Step.Frequency.Exact.phase

end YMCS.Torus.WilsonLoop.Time
