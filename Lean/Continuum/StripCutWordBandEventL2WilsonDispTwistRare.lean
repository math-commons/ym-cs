import StripCutWordBandEventL2WilsonDispTwistCollapse
/-! On the same sequence of cutoffs, the level-zero probability of any fixed low-loss event decays at the cubic scale. -/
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

theorem rare_bound (w : Scales α R g L ψ φ) (u : 0 < Z i) (P Q : ℕ → ℝ) (M : ℝ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop,
      scale3 (perimeterSize α R P Q i (ψ t)) *
        (price (budget R g (Z i)) * (exp (-M) * massAt g 0 α R L P Q Z ψ φ i a t M)) ≤
          2*(256:ℝ)^3 := by
  filter_upwards [decay w u P Q] with a h
  filter_upwards [h] with t e
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (compare_mass w 0 P Q Z i a t M).1
      (price_pos _).le) (scale3_nn _)).trans e

theorem rare (w : Scales α R g L ψ φ) (u : 0 < Z i) (v : 0 < P i ∨ 0 < Q i)
    (M : ℝ) (p : 0 < c) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, massAt g 0 α R L P Q Z ψ φ i a t M < c := by
  filter_upwards [vanishing w u v (mul_pos (exp_pos (-M)) p)] with a h
  filter_upwards [h] with t e
  exact lt_of_mul_lt_mul_left (((compare_mass w 0 P Q Z i a t M).1).trans_lt e) (exp_pos _).le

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
