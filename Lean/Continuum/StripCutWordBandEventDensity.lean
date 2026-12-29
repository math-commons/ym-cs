import StripCutWordBandEventBernoulli
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
/-! The signed response has a real integrable mean-zero density against an actual one-slice probability. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

open Measure VectorMeasure

theorem dominated (p : 0 ≤ β) (k : ℤ) (u : Word A B 0)
    (m r : ℕ) (z : 0 < s) :
    let ν := responseMeasure β k u (m+2*r*s) s r
    let μ := law β k A B m (2*(2*r)*s+(4*s-1))
    ν ≪ᵥ μ.toENNRealVectorMeasure := by
  refine VectorMeasure.AbsolutelyContinuous.mk fun S h x => ?_
  rw [Measure.toENNRealVectorMeasure_apply_measurable h] at x
  have e := bernoulli p k u m r z h
  dsimp only at e
  rw [measureReal_def,x,ENNReal.toReal_zero,zero_mul,zero_mul] at e
  exact sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _))

theorem has_density (p : 0 ≤ β) (k : ℤ) (u : Word A B 0)
    (m r : ℕ) (z : 0 < s) :
    let ν := responseMeasure β k u (m+2*r*s) s r
    let μ := law β k A B m (2*(2*r)*s+(4*s-1))
    IsProbabilityMeasure μ ∧ ∃ f : SliceSpace A B → ℝ,
      Integrable f μ ∧ (∫ x, f x ∂μ) = 0 ∧ μ.withDensityᵥ f = ν := by
  intro ν μ
  haveI h : IsProbabilityMeasure μ := law_probability p k _ _ _ _
  have e := SignedMeasure.withDensityᵥ_rnDeriv_eq ν μ (dominated p k u m r z)
  have l := SignedMeasure.integrable_rnDeriv ν μ
  refine ⟨h,ν.rnDeriv μ,l,?_,e⟩
  have y := congrArg (fun q : SignedMeasure (SliceSpace A B) => q Set.univ) e
  rw [withDensityᵥ_apply l MeasurableSet.univ,setIntegral_univ] at y
  exact y.trans (mass_zero p k u _ _ z)

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
