import StripCutWordBandEventL2WilsonCovariance
/-! The interacting equal-time covariance of two independent choices of detour controls every delayed path test. -/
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

def pairAt (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i a t : ℕ)
    (s : Detours α R L Z ψ φ i a t × Detours α R L Z ψ φ i a t) :=
  covariance (spatialLaw g k α R (L (φ a)) 0 (ψ t))
    (ramp (pathAt α R L P Q Z ψ φ i a t s.1)) (ramp (pathAt α R L P Q Z ψ φ i a t s.2))

theorem overlap (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i a t : ℕ) :
    sliceVar g k α R (L (φ a)) 0 (ψ t) (ribbon α R L P Q Z i (φ a) (ψ t)) =
    mean (pairAt g k α R L P Q Z ψ φ i a t) := by
  let ρ := spatialLaw g k α R (L (φ a)) 0 (ψ t)
  letI : IsProbabilityMeasure ρ := law_probability (w.beta t) k _ _ _ _
  dsimp only [sliceVar]
  rw [var_eq (w.beta t)]
  exact spread_mean (ρ:=ρ) (fun s => ramp (pathAt α R L P Q Z ψ φ i a t s))

theorem pair_bound (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ s,
    (4*(r:ℝ)+1)^2 * (4 * pathSlope g k α R L P Q Z ψ φ i r a t s ^ 2) ≤
      mean (pairAt g k α R L P Q Z ψ φ i a t) := by
  filter_upwards [rate w k (ribbon α R L P Q Z) i r,path_square w k P Q Z i r] with a x y
  filter_upwards [x,y] with t f e
  intro s
  rw [← overlap w]
  exact (mul_le_mul_of_nonneg_left (e s) (sq_nonneg _)).trans f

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
