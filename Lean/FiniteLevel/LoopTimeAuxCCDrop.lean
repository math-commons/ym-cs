import LoopTimeAuxCCMotion
/-!
# One macroscopic sample compared to the short schedules tests charged activity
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


theorem short_drop_iff {t : ℝ} (p : 0 < t) :
    ShortDrop B a φ y t ↔ 0 < (τ y:Measure Band) Beam.active := by
  rw [← live_motion _ p]
  have l := z.rounded_limit B b u w y p
  constructor
  · rintro ⟨c,h,v⟩
    obtain ⟨j,f,r,k⟩ := common_edge B z b u w
    exact (lt_add_of_pos_right _ h).trans_le
      (le_of_tendsto_of_tendsto (l.add_const c) (k y) (v j f r))
  intro h
  let X := (τ y:Measure Band).real Beam.live - heat (τ y) t
  have q : 0 < X := sub_pos.mpr h
  refine ⟨X/4,by positivity,fun j _ v => ?_⟩
  have d := (small_iff B y z b u w).mpr (le_refl _)
  obtain ⟨δ,f,g⟩ := d (X/4) (by positivity)
  have r := (z.at_zero y).eventually (le_mem_nhds
    (show heat (τ y) 0-X/4 < heat (τ y) 0 by linarith))
  have a₀ := l.eventually (ge_mem_nhds (show heat (τ y) t < heat (τ y) t+X/4 by linarith))
  filter_upwards [g,v.eventually (ge_mem_nhds f),r,a₀] with i m k v₀ d₀
  have h₀ := (abs_le.mp (m (j i) k)).1
  have ms : MeasurableSet Beam.live :=
    (isOpen_lt continuous_const continuous_subtype_val).measurableSet
  rw [measureReal_compl ms,← mass_zero] at h₀
  change heat (τ y) 0-X/4 ≤ ((B (φ i)).pick y).arc 0 at v₀
  change ((B (φ i)).pick y).arc (Beam.date _ (a (φ i)) t) ≤ heat (τ y) t+X/4 at d₀
  unfold X at *
  linarith

end Aux
end Charge

#print axioms Charge.Aux.short_drop_iff

end YMCS.Torus.WilsonLoop.Time
