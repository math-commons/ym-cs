import StripCutWordBandEventL2Projection
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
/-! For a finite statistic the squared density norm is a sum of signed responses squared divided by their event probabilities. Empty cells contribute zero. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
variable {proj : X → Y}

lemma Valid.atom [MeasurableSingletonClass X] (e : Valid ρ ν) (x : X) :
    ν {x} = ρ.real {x} * ν.rnDeriv ρ x := by
  have a := congrArg (fun q : SignedMeasure X => q {x}) e.density
  rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) (measurableSet_singleton x),
    integral_singleton,smul_eq_mul] at a
  exact a.symm

theorem Valid.discrete [Fintype X] [MeasurableSingletonClass X] (e : Valid ρ ν) :
    value ρ ν = ∑ x, (ν {x})^2 / ρ.real {x} := by
  rw [value,information,integral_fintype e.finite]
  refine sum_congr rfl fun x _ => ?_
  rw [e.atom,smul_eq_mul]
  by_cases a : ρ.real {x} = 0
  · simp [a]
  field_simp

def histogram [Fintype Y] (ρ : Measure X) (ν : SignedMeasure X) (proj : X → Y) :=
  ∑ y, (ν (proj ⁻¹' {y}))^2 / ρ.real (proj ⁻¹' {y})

theorem Valid.hist [Fintype Y] [MeasurableSingletonClass Y]
    (e : Valid ρ ν) (a : Measurable proj) :
    histogram ρ ν proj = seen ρ ν proj := by
  rw [seen,(e.project a).1.discrete,histogram]
  refine sum_congr rfl fun y _ => ?_
  rw [VectorMeasure.map_apply _ a (measurableSet_singleton y),
    measureReal_def,measureReal_def,Measure.map_apply a (measurableSet_singleton y)]

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
