import LoopTimeAuxCCWindowBoth
/-!
# Optimal uniform modulus and continuity along every coalescing mesh schedule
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Beam
open scoped Polynomial BoundedContinuousFunction

variable {μ ν : FiniteMeasure Band}

variable {m : ℕ → ℕ} {a : ℕ → ℝ} (B : ∀ i, Cube (m i)) {φ : ℕ → ℕ}
    {τ : Beam.Label → FiniteMeasure Band}

variable (y : Beam.Label)

variable {L : ℝ} (z : Beam.Joint B a φ τ) (b : ∀ i, 0 < a i) (u : Tendsto a atTop (𝓝 0))
    (w : Tendsto (fun i => a i * m i) atTop atTop)
include z b u w


theorem small_iff :
    SmallWindow B a φ y L ↔ (τ y : Measure Band).real Beam.liveᶜ ≤ L := by
  have h : MeasurableSet Beam.live :=
    (isOpen_lt continuous_const continuous_subtype_val).measurableSet
  rw [measureReal_compl h,← mass_zero]
  exact ⟨contact_of_window B y z b u w,window_of_contact B y z b u w⟩

theorem start_cont (h : (τ y : Measure Band) Beam.liveᶜ = 0)
    (j : ∀ i, T (m (φ i))) (p : Tendsto (fun i => a (φ i)*(j i).val) atTop (𝓝 0)) :
    Tendsto (fun i => ((B (φ i)).pick y).arc (j i)) atTop (𝓝 (heat (τ y) 0)) := by
  have d : SmallWindow B a φ y 0 := (small_iff B y z b u w).mpr
    (by simp [Measure.real,h])
  have g : Tendsto (fun i => ((B (φ i)).pick y).arc (j i) - ((B (φ i)).pick y).arc 0)
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨δ,q,r⟩ := d (ε/2) (by positivity)
    filter_upwards [r,p.eventually (ge_mem_nhds q)] with i hi ht
    rw [Real.dist_eq,sub_zero]
    exact (hi (j i) ht).trans_lt (by linarith)
  simpa only [sub_add_cancel,zero_add] using g.add (z.at_zero y)

end Aux
end Charge

#print axioms Charge.Aux.small_iff
#print axioms Charge.Aux.start_cont

end YMCS.Torus.WilsonLoop.Time
