import LoopTimeAuxCCMesoscopic
/-!
# Testing positive-time survival using only short physical intervals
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

lemma heat_positive (μ : FiniteMeasure Band) {t : ℝ} (p : 0 < t) :
    0 < heat μ t ↔ 0 < (μ:Measure Band).real Beam.live := by
  have h : Function.support (fun x : Band => (x:ℝ)^t) = Beam.live := by
    ext x
    change (x:ℝ)^t ≠ 0 ↔ 0 < (x:ℝ)
    rcases x.2.1.eq_or_lt with v | v
    · rw [← v,Real.zero_rpow p.ne']
      simp
    exact iff_of_true (Real.rpow_pos_of_pos v _).ne' v
  rw [heat,integral_pos_iff_support_of_nonneg (fun x => Real.rpow_nonneg x.2.1 _)
    (kernel_int μ p.le),h,Measure.real,ENNReal.toReal_pos_iff]
  exact (and_iff_left (measure_lt_top _ _)).symm

def ShortFloor (a : ℕ → ℝ) (φ : ℕ → ℕ) (y : Beam.Label) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ j : ∀ i, T (m (φ i)),
    Tendsto (fun i => (j i).val) atTop atTop →
    Tendsto (fun i => a (φ i)*(j i).val) atTop (𝓝 0) →
    ∀ᶠ i in atTop, c ≤ ((B (φ i)).pick y).arc (j i)

def AtStart (a : ℕ → ℝ) (φ : ℕ → ℕ) (y : Beam.Label) : Prop :=
  ∀ j : ∀ i, T (m (φ i)),
    Tendsto (fun i => (j i).val) atTop atTop →
    Tendsto (fun i => a (φ i)*(j i).val) atTop (𝓝 0) →
    Tendsto (fun i => ((B (φ i)).pick y).arc (j i) - ((B (φ i)).pick y).arc 0) atTop (𝓝 0)

end Aux
end Charge

#print axioms Charge.Aux.heat_positive

end YMCS.Torus.WilsonLoop.Time
