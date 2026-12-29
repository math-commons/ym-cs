import StripCutWordBandEventL2Supremum
/-! Push the probability and the signed response through the same measurable spatial observation. The two resulting measures still have an integrable centered density. -/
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

open Measure VectorMeasure

lemma Valid.mass_zero (e : Valid ρ ν) : ν Set.univ = 0 := by
  have q := congrArg (fun r : SignedMeasure X => r Set.univ) e.density
  rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) MeasurableSet.univ,
    setIntegral_univ,e.zero] at q
  exact q.symm

lemma Valid.push (e : Valid ρ ν) (a : Measurable proj) :
    IsProbabilityMeasure (ρ.map proj) ∧
      (ρ.map proj).withDensityᵥ (SignedMeasure.rnDeriv (ν.map proj) (ρ.map proj)) = ν.map proj ∧
      (∫ y, SignedMeasure.rnDeriv (ν.map proj) (ρ.map proj) y ∂(ρ.map proj)) = 0 := by
  letI := e.prob
  letI b : IsProbabilityMeasure (ρ.map proj) := Measure.isProbabilityMeasure_map a.aemeasurable
  have d := (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq ν ρ).mpr e.density
  have h : ν.map proj ≪ᵥ (ρ.map proj).toENNRealVectorMeasure := by
    refine VectorMeasure.AbsolutelyContinuous.mk fun S l q => ?_
    rw [Measure.toENNRealVectorMeasure_apply_measurable l,Measure.map_apply a l] at q
    rw [VectorMeasure.map_apply _ a l]
    exact d (by rw [Measure.toENNRealVectorMeasure_apply_measurable (a l),q])
  have y := SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ h
  refine ⟨b,y,?_⟩
  have q := congrArg (fun r : SignedMeasure Y => r Set.univ) y
  rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) MeasurableSet.univ,
    setIntegral_univ,VectorMeasure.map_apply _ a MeasurableSet.univ,Set.preimage_univ,
    e.mass_zero] at q
  exact q

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
