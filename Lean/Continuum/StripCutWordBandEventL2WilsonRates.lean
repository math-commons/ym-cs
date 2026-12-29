import StripCutWordBandEventL2WilsonTail
/-! At a fixed physical delay the degree-one trace bound and the full scalar moment tests sit between the detour slope and the unrestricted information. -/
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

theorem path_square (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ s,
    4*(pathSlope g k α R L P Q Z ψ φ i r a t s)^2 ≤
      powerAt g k (ribbon α R L P Q Z) ψ φ i r a t := by
  filter_upwards [sandwich w k P Q Z i r] with a b
  filter_upwards [b] with t y
  exact fun s => (y s).1.trans ((y s).2 _ _)

theorem path_bounded (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ s,
    pathSlope g k α R L P Q Z ψ φ i r a t s ≤ 1 := by
  let U := ribbon α R L P Q Z
  filter_upwards [path_square w k P Q Z i r,live w k U i r] with a b d
  filter_upwards [b,d] with t y e
  intro s
  have h := (y s).trans (e.2.1.trans (w.bounds k U (fun _ => 0) i (2*r) a t).2.2.2.2.2)
  nlinarith only [h]

def Hit (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (c : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∃ s, c ≤ pathSlope g k α R L P Q Z ψ φ i 0 a t s

def Often (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (c : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, c ≤ fraction (pathSlope g k α R L P Q Z ψ φ i 0 a t) c

def Signal (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (c : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∃ s F d, c ≤ pathTable g k α R L P Q Z ψ φ i 0 a t s F d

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
