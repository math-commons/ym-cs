import LoopTimeAuxCCSurvival
/-!
# No endpoint contact atom under the one-step bound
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

lemma live_le (μ : FiniteMeasure Band) :
    (μ:Measure Band).real Beam.live ≤ heat μ 0 := by
  rw [mass_zero]
  exact measureReal_mono (Set.subset_univ _)

lemma live_eq (z : Beam.Joint B a φ τ) (b : ∀ i, 0 < a i) (u : Tendsto a atTop (𝓝 0))
    (w : Tendsto (fun i => a i * m i) atTop atTop) {M : ℝ} (d : OneStep B a M) :
    ∀ p, (τ (p,false):Measure Band).real Beam.live = heat (τ (p,false)) 0 := by
  have q : Tendsto (fun t : ℝ => 2*Real.exp (-M*t)) (𝓝[>] 0) (𝓝 2) := by
    have h : Continuous (fun t : ℝ => 2*Real.exp (-M*t)) := by fun_prop
    simpa using (h.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto
  have y := ((positive_edge (τ (true,false))).const_mul 2).add
    ((positive_edge (τ (false,false))).const_mul 3)
  have f := le_of_tendsto_of_tendsto q y (show ∀ᶠ t in 𝓝[>] (0:ℝ),
      2*Real.exp (-M*t) ≤ jointHeat τ t from
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).mono fun _ h => survival B z b u w d h)
  have v := joint_at_zero B z
  unfold jointHeat at v
  intro p
  cases p <;> linarith [live_le (τ (true,false)),live_le (τ (false,false))]

theorem no_contact (z : Beam.Joint B a φ τ) (b : ∀ i, 0 < a i) (u : Tendsto a atTop (𝓝 0))
    (w : Tendsto (fun i => a i * m i) atTop atTop) {M : ℝ} (d : OneStep B a M)
    (y : Beam.Label) : (τ y : Measure Band) Beam.liveᶜ = 0 := by
  have m : MeasurableSet Beam.live :=
    (isOpen_lt continuous_const continuous_subtype_val).measurableSet
  have v : (τ y:Measure Band).real Beam.live = heat (τ y) 0 := by
    rcases y with ⟨p,_|_⟩
    · exact live_eq B z b u w d p
    rw [← joint_pair B z b u w p]
    exact live_eq B z b u w d p
  rw [mass_zero] at v
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp
  change (τ y:Measure Band).real Beam.liveᶜ = _
  rw [measureReal_compl m,v,sub_self,ENNReal.toReal_zero]

end Aux
end Charge

#print axioms Charge.Aux.live_eq
#print axioms Charge.Aux.no_contact

end YMCS.Torus.WilsonLoop.Time
