import StripCutWordBandEventL2WilsonDispTwistCollapse
/-! The independently detoured normalized trace vanishes in mean square on the actual spatial marginal, before reconstruction. -/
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
namespace Twist
open Rectangle Function
variable {β : ℝ}
open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

def residual (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i a t : ℕ) :=
  ∫ X, (2 * (ribbon α R L P Q Z i (φ a) (ψ t) 0).f X - 1)^2
    ∂spatialLaw g k α R (L (φ a)) 0 (ψ t)

theorem residual_le (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop,
    residual g k α R L P Q Z ψ φ i a t ≤ laplaceAt g k α R L P Q Z ψ φ i a t := by
  filter_upwards [fits_rim w P Q i] with a e
  filter_upwards [e] with t h
  let μ := spatialLaw g k α R (L (φ a)) 0 (ψ t)
  letI : IsProbabilityMeasure μ := law_probability (w.beta t) k _ _ _ _
  exact integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (damping_int (μ₀:=μ) (ticksAt α R (Z i) (ψ t)) (rim α R L P Q ψ φ i a t))
    (.of_forall (attenuate h.1 _))

theorem mean_square (w : Scales α R g L ψ φ) (u : 0 < Z i) (v : 0 < P i ∨ 0 < Q i)
    (p : 0 < c) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, residual g 0 α R L P Q Z ψ φ i a t < c := by
  filter_upwards [residual_le w 0 P Q Z i,vanishing w u v p] with a h y
  filter_upwards [h,y] with t b q
  exact lt_of_le_of_lt b q

end Twist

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
