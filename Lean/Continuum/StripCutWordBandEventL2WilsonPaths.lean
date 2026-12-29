import StripCutWordBandEventL2WilsonMean
import StripCutWordBandEventL2WilsonCriteria
import StripCutWordBandLinkTests
/-! The label remains the fixed smeared rectangle. Only the comparison path changes with the lattice. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

abbrev Detours (α : ℕ → ℝ) (R : ℝ) (L Z : ℕ → ℝ) (ψ φ : ℕ → ℕ) (i a t : ℕ) :=
  Rectangle.Choices (spatialShape α R (L (φ a)) (ψ t)) (ticksAt α R (Z i) (ψ t))

def pathAt (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ) (ψ φ : ℕ → ℕ) (i a t : ℕ)
    (s : Detours α R L Z ψ φ i a t) :=
  path (0,0) (ticksAt α R (P i) (ψ t)) (ticksAt α R (Q i) (ψ t)) s

abbrev ribbon (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ) : Slices α R L :=
  Rectangle.thick α R L P Q Z

def slope (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i r a t : ℕ)
    (f : Mask (Sites α R (L (φ a)) (ψ t))) :=
  mixedSpeed g k V (fun _ => 0) ψ φ i r a t (single _ _ f)

def pathSlope (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i r a t : ℕ) (s : Detours α R L Z ψ φ i a t) :=
  slope g k (ribbon α R L P Q Z) ψ φ i r a t (ramp (pathAt α R L P Q Z ψ φ i a t s))

theorem slope_eq (w : Scales α R g L ψ φ) (k : ℤ) (V : Slices α R L) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ f,
    slope g k V ψ φ i r a t f = score (spatialLaw g k α R (L (φ a)) r (ψ t))
      (SignedMeasure.rnDeriv (atScale g k V ψ φ i r a t)
        (spatialLaw g k α R (L (φ a)) r (ψ t))) f.f := by
  filter_upwards [w.room 0 (2*(2*r))] with a y
  filter_upwards [y] with j e
  intro f
  dsimp only [slope,mixedSpeed,atScale]
  rw [reserve_add _ _ _ _ _ e]
  exact reads (w.beta j) k _ (single _ _ f) _ _ (positive_ticks _ _ _ _)

lemma self_slope (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i r a t : ℕ) :
    slope g k V ψ φ i r a t (V i (φ a) (ψ t) 0) =
      readout g k V (fun _ => 0) ψ φ i r speed a t := by
  rw [slope,single_word]
  rfl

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
