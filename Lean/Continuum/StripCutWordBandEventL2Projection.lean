import StripCutWordBandEventL2Observe
/-! Projecting a slice onto any finite window of links can only lose squared response. The inequality also applies to arbitrary measurable statistics. -/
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

lemma Valid.transfer (e : Valid ρ ν) (a : Measurable proj) (f : Mask Y) :
    score (ρ.map proj) (SignedMeasure.rnDeriv (ν.map proj) (ρ.map proj)) f.f =
      score ρ (ν.rnDeriv ρ) (f.pull a).f := by
  have y := push_represents a (SignedMeasure.integrable_rnDeriv ν ρ)
  rw [pushed,e.density] at y
  exact (score_eq y (SignedMeasure.integrable_rnDeriv _ _) (e.push a).2.1 f).symm

lemma spread_map (ρ : Measure X) (a : Measurable proj) (f : Mask Y) :
    spread (ρ.map proj) f.f = spread ρ (f.pull a).f := by
  rw [spread,integral_map a.aemeasurable (f.meas.pow_const 2).aestronglyMeasurable,
    integral_map a.aemeasurable f.meas.aestronglyMeasurable]
  rfl

def seen (ρ : Measure X) (ν : SignedMeasure X) (proj : X → Y) :=
  value (ρ.map proj) (ν.map proj)

theorem Valid.project (e : Valid ρ ν) (a : Measurable proj) :
    Valid (ρ.map proj) (ν.map proj) ∧ seen ρ ν proj ≤ value ρ ν := by
  obtain ⟨b,l,z⟩ := e.push a
  letI := b
  have h : Controls (ρ.map proj) (SignedMeasure.rnDeriv (ν.map proj) (ρ.map proj)) (value ρ ν) := by
    intro f
    rw [e.transfer a,spread_map _ a]
    exact e.bound _
  have t := h.square (information_nn _ _) (SignedMeasure.integrable_rnDeriv _ _)
    (SignedMeasure.measurable_rnDeriv _ _) z
  exact ⟨⟨b,l,z,t.1⟩,t.2⟩

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
