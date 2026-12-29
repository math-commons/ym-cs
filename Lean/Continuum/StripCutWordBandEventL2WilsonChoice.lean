import StripCutWordBandEventL2WilsonPaths
/-! The self slope is the mean signed response over detours of its second rectangle. A single detour always reaches this mean. -/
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

theorem path_mean (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop,
    readout g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ i r speed a t =
      mean (pathSlope g k α R L P Q Z ψ φ i r a t) := by
  filter_upwards [slope_eq w k (ribbon α R L P Q Z) i r] with a b
  filter_upwards [b] with t e
  rw [← self_slope,e]
  have h : pathSlope g k α R L P Q Z ψ φ i r a t =
      fun s => score (spatialLaw g k α R (L (φ a)) r (ψ t))
        (SignedMeasure.rnDeriv (atScale g k (ribbon α R L P Q Z) ψ φ i r a t)
          (spatialLaw g k α R (L (φ a)) r (ψ t)))
        (ramp (pathAt α R L P Q Z ψ φ i a t s)).f := funext fun s => e _
  rw [h,← mean_score (fun s => ramp (pathAt α R L P Q Z ψ φ i a t s))]
  rfl

theorem choice (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∃ s,
    readout g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ i r speed a t ≤
      pathSlope g k α R L P Q Z ψ φ i r a t s := by
  filter_upwards [path_mean w k P Q Z i r] with a b
  filter_upwards [b] with t e
  rw [e]
  exact mean_pick _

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
