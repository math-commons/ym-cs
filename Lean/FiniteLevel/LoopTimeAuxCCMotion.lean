import LoopTimeAuxCCStart
/-!
# Strict loss from the live edge detects interior spectrum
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

theorem live_motion (μ : FiniteMeasure Band) {t : ℝ} (p : 0 < t) :
    heat μ t < (μ:Measure Band).real Beam.live ↔ 0 < (μ:Measure Band) Beam.active := by
  have k : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have r : ∀ᶠ s in 𝓝[>] (0:ℝ), s < t := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)
  constructor
  · intro h
    obtain ⟨s,⟨u,v⟩,d⟩ := ((k.and r).and ((positive_edge μ).eventually (lt_mem_nhds h))).exists
    exact (Beam.activity μ u v).mp d
  intro h
  have d := (Beam.activity μ (show 0 < t/2 by positivity) (show t/2 < t by linarith)).mpr h
  refine d.trans_le (ge_of_tendsto (positive_edge μ) ?_)
  filter_upwards [k,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds
    (show 0 < t/2 by positivity))] with s v q
  exact decreasing μ v q

def ShortDrop (a : ℕ → ℝ) (φ : ℕ → ℕ) (y : Beam.Label) (t : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ j : ∀ i, T (m (φ i)),
    Tendsto (fun i => (j i).val) atTop atTop →
    Tendsto (fun i => a (φ i)*(j i).val) atTop (𝓝 0) →
    ∀ᶠ i in atTop, ((B (φ i)).pick y).arc (Beam.date _ (a (φ i)) t) + c ≤
      ((B (φ i)).pick y).arc (j i)

end Aux
end Charge

#print axioms Charge.Aux.live_motion

end YMCS.Torus.WilsonLoop.Time
