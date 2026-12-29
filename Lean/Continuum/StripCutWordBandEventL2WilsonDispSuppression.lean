import StripCutWordBandEventL2WilsonDispRegular
/-! A finite collection of one-strip probability bounds controls every delayed comparison slope at the same cutoff. -/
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
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

def Window (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i a t : ℕ) (C : ℝ) :=
  Region (spatialLaw g k α R (L (φ a)) 0 (ψ t)) (ticksAt α R (Z i) (ψ t))
    (perimeterSize α R P Q i (ψ t)) C

theorem window_bound (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ C, 1 ≤ C → Window g k α R L P Q Z ψ φ i a t C →
    scale3 (perimeterSize α R P Q i (ψ t)) * laplaceAt g k α R L P Q Z ψ φ i a t ≤
      2*C := by
  filter_upwards [envelope w k P Q Z i] with a h
  filter_upwards [h] with t e
  obtain ⟨x,o,d,u,v,q⟩ := e
  intro C p b
  letI : IsProbabilityMeasure (spatialLaw g k α R (L (φ a)) 0 (ψ t)) :=
    law_probability (w.beta t) k _ _ _ _
  letI : IsProbabilityMeasure (stripLaw g k α R (L (φ a)) (ψ t) x o d) :=
    Measure.isProbabilityMeasure_map (strip_cont x o d).measurable.aemeasurable
  exact (mul_le_mul_of_nonneg_left q (scale3_nn _)).trans
    (estimate (stripLaw g k α R (L (φ a)) (ψ t) x o d) p (b x o d u v))

theorem suppressed (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ C, 1 ≤ C → Window g k α R L P Q Z ψ φ i a t C →
    ∀ s, scale3 (perimeterSize α R P Q i (ψ t)) *
      (16 * (4*(r:ℝ)+1)^2 * pathSlope g k α R L P Q Z ψ φ i r a t s ^ 2) ≤ 2*C := by
  filter_upwards [window_bound w k P Q Z i,slope_loss w k P Q Z i r] with a h j
  filter_upwards [h,j] with t e z
  exact fun C p b s => (mul_le_mul_of_nonneg_left (z s) (scale3_nn _)).trans (e C p b)

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
