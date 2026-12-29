import LoopTimeAuxCCTest
/-!
# Identification of the contact atom and a one-step continuity test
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


theorem at_start_iff :
    AtStart B a φ y ↔ (τ y:Measure Band) Beam.liveᶜ = 0 := by
  constructor
  · intro h
    obtain ⟨j,f,r,k⟩ := common_edge B z b u w
    have d := tendsto_nhds_unique ((k y).sub (z.at_zero y)) (h j f r)
    have e := sub_eq_zero.mp d
    rw [mass_zero] at e
    have ms : MeasurableSet Beam.live :=
      (isOpen_lt continuous_const continuous_subtype_val).measurableSet
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp
    change (τ y:Measure Band).real Beam.liveᶜ = _
    rw [measureReal_compl ms,e,sub_self,ENNReal.toReal_zero]
  intro h j _ g
  simpa only [sub_self] using (start_cont B y z b u w h j g).sub (z.at_zero y)

theorem step_cont {M : ℝ} (d : OneStep B a M) :
    AtStart B a φ y ∧
      (ShortFloor B a φ y ↔ 0 < heat (τ y) 0) := by
  have h := no_contact B z b u w d y
  refine ⟨(at_start_iff B y z b u w).mpr h,?_⟩
  have q := (small_iff B y z b u w).mpr
    (show (τ y:Measure Band).real Beam.liveᶜ ≤ 0 by simp [Measure.real,h])
  rw [short_floor_iff B y z b u w zero_lt_one,heat_positive _ zero_lt_one]
  exact iff_of_eq (congrArg (fun x : ℝ => 0 < x) (le_antisymm (live_le _)
    (sub_nonpos.mp (contact_of_window B y z b u w q))))

end Aux
end Charge

#print axioms Charge.Aux.at_start_iff
#print axioms Charge.Aux.step_cont

end YMCS.Torus.WilsonLoop.Time
