import StripCutWordBandEventL2WilsonDispScale
/-! Uniform quantitative loss for every delayed detour and for the entire finite weighted sum of the optimal information. -/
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

theorem power_loss (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop,
    4 * (4*(r:ℝ)+1)^2 * powerAt g k (ribbon α R L P Q Z) ψ φ i r a t ≤
      laplaceAt g k α R L P Q Z ψ φ i a t := by
  filter_upwards [rate w k (ribbon α R L P Q Z) i r,slice_bound w k P Q Z i] with a b y
  filter_upwards [b,y] with t d e
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 4)).trans e

theorem weighted_loss (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i n : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop,
    4 * payoff (fun r => powerAt g k (ribbon α R L P Q Z) ψ φ i r a t) n ≤
      laplaceAt g k α R L P Q Z ψ φ i a t := by
  filter_upwards [series w k (ribbon α R L P Q Z) i n,slice_bound w k P Q Z i] with a b y
  filter_upwards [b,y] with t d e
  exact (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 4)).trans e

theorem slope_loss (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ s,
    16 * (4*(r:ℝ)+1)^2 * pathSlope g k α R L P Q Z ψ φ i r a t s ^ 2 ≤
      laplaceAt g k α R L P Q Z ψ φ i a t := by
  filter_upwards [power_loss w k P Q Z i r,path_square w k P Q Z i r] with a b y
  filter_upwards [b,y] with t d e
  intro s
  have v := mul_le_mul_of_nonneg_left (e s) (by positivity : 0 ≤ 4 * (4*(r:ℝ)+1)^2)
  linarith only [d,v]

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
