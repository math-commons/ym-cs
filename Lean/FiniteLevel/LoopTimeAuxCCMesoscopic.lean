import LoopTimeAuxCCDiagonal
/-!
# A common diverging lattice separation attains the live edge in every channel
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


theorem common_edge :
    ∃ j : ∀ i, T (m (φ i)), Tendsto (fun i => (j i).val) atTop atTop ∧
      Tendsto (fun i => a (φ i)*(j i).val) atTop (𝓝 0) ∧
      ∀ y, Tendsto (fun i => ((B (φ i)).pick y).arc (j i))
        atTop (𝓝 ((τ y:Measure Band).real Beam.live)) := by
  obtain ⟨t,_,p,h⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  obtain ⟨g,d,v⟩ := slow_schedule
    (fun i s => neat (B (φ i)) (a (φ i)) (t s) τ s)
    (fun s => matched_dates B z b u w (p s) s)
  let j := fun i => Beam.date (m (φ i)) (a (φ i)) (t (g i))
  have u₀ := (h.comp d).mono_right nhdsWithin_le_nhds
  refine ⟨j,tendsto_atTop_mono' atTop (v.mono fun _ a => a.1) d,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u₀
      (Eventually.of_forall fun i => mul_nonneg (b _).le (Nat.cast_nonneg _))
      (v.mono fun _ a => a.2.1),fun y => ?_⟩
  have diff : Tendsto (fun i => ((B (φ i)).pick y).arc (j i) - heat (τ y) (t (g i)))
      atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq,sub_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u₀
      (Eventually.of_forall fun i => abs_nonneg _)
      (v.mono fun _ a => by simpa [Real.dist_eq,j] using (a.2.2 y).le)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add]
    using diff.add ((positive_edge (τ y)).comp (h.comp d))

end Aux
end Charge

#print axioms Charge.Aux.common_edge

end YMCS.Torus.WilsonLoop.Time
