import LoopTimeAuxCCLive
/-!
# Survival at one positive time equals a uniform lower bound on every coalescing schedule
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


theorem short_floor_iff {t : ℝ} (p : 0 < t) :
    ShortFloor B a φ y ↔ 0 < heat (τ y) t := by
  rw [heat_positive _ p]
  constructor
  · rintro ⟨c,h,v⟩
    obtain ⟨j,f,r,k⟩ := common_edge B z b u w
    exact h.trans_le (ge_of_tendsto (k y) (v j f r))
  intro h
  let X := (τ y:Measure Band).real Beam.live
  have q : 0 < X := h
  refine ⟨X/2,by positivity,fun j _ v => ?_⟩
  have d := (small_iff B y z b u w).mpr (le_refl _)
  obtain ⟨δ,f,g⟩ := d (X/4) (by positivity)
  have r := (z.at_zero y).eventually (le_mem_nhds
    (show heat (τ y) 0-X/4 < heat (τ y) 0 by linarith))
  filter_upwards [g,v.eventually (ge_mem_nhds f),r] with i m k l
  have t := (abs_le.mp (m (j i) k)).1
  have ms : MeasurableSet Beam.live :=
    (isOpen_lt continuous_const continuous_subtype_val).measurableSet
  rw [measureReal_compl ms,← mass_zero] at t
  change heat (τ y) 0-X/4 ≤ ((B (φ i)).pick y).arc 0 at l
  unfold X at *
  linarith

end Aux
end Charge

#print axioms Charge.Aux.short_floor_iff

end YMCS.Torus.WilsonLoop.Time
