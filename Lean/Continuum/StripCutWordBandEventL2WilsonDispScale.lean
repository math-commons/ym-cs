import StripCutWordBandEventL2WilsonDispRoom
import StripCutWordBandEventL2WilsonDispThreshold
/-! The expected exponential contraction on the unshifted spatial probability bounds the variance of the actual fixed smeared label. -/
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

def laplaceAt (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i a t : ℕ) :=
  damping (spatialLaw g k α R (L (φ a)) 0 (ψ t)) (ticksAt α R (Z i) (ψ t))
    (rim α R L P Q ψ φ i a t)

def massAt (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i a t : ℕ) (M : ℝ) :=
  (spatialLaw g k α R (L (φ a)) 0 (ψ t)).real
    (below (ticksAt α R (Z i) (ψ t)) (rim α R L P Q ψ φ i a t) M)

theorem slice_bound (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop,
    4 * sliceVar g k α R (L (φ a)) 0 (ψ t) (ribbon α R L P Q Z i (φ a) (ψ t)) ≤
      laplaceAt g k α R L P Q Z ψ φ i a t := by
  filter_upwards [fits_rim w P Q i] with a y
  filter_upwards [y] with t h
  let μ₀ := spatialLaw g k α R (L (φ a)) 0 (ψ t)
  letI : IsProbabilityMeasure μ₀ := law_probability (w.beta t) k _ _ _ _
  dsimp only [sliceVar]
  rw [var_eq (w.beta t)]
  exact variance_le (μ₀:=μ₀) h.1 (ticksAt α R (Z i) (ψ t))

theorem compare_mass (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i a t : ℕ) (M : ℝ) :
    exp (-M) * massAt g k α R L P Q Z ψ φ i a t M ≤ laplaceAt g k α R L P Q Z ψ φ i a t ∧
    laplaceAt g k α R L P Q Z ψ φ i a t ≤ massAt g k α R L P Q Z ψ φ i a t M + exp (-M) := by
  letI : IsProbabilityMeasure (spatialLaw g k α R (L (φ a)) 0 (ψ t)) :=
    law_probability (w.beta t) k _ _ _ _
  exact ⟨split_lower _ _ _,split_upper _ _ _⟩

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
