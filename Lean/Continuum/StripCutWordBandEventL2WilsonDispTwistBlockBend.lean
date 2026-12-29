import StripCutWordBandEventL2WilsonDispTwistCondProductFormula
/-! The two-sided Wilson rotation estimate with a spectator weight on untouched links. -/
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
namespace Block
variable {k : ℤ}

variable {p : ℕ → Site N × Axis} {a : Axis}
variable {L : Field N → SU} {W : Field N → ℝ} {f : SU → ℝ}

def Untouched (p : ℕ → Site N × Axis) (m : ℕ) (W : Field N → ℝ) :=
  ∀ V U, W (bend p V m U) = W U

def read (β : ℝ) (L : Field N → SU) (W : Field N → ℝ) (f : SU → ℝ) (Q : SU) :=
  mass β fun U => f (Q * L U) * W U

theorem tilted_turn (h : Straight p m a) (β : ℝ) (c : Continuous L) (t : mobile p m L)
    (b : Continuous f) (w : Continuous W) (u : Untouched p m W) (V : SU) :
    (∫ U, f (L U) * W U * Torus.gauge β (bend p V m U) ∂prior N) =
      read β L W f (V^m)⁻¹ := by
  have j : Continuous (fun U => f ((V^m)⁻¹ * L U) * W U) :=
    (b.comp (continuous_const.mul c)).mul w
  rw [read,← mass_bend h β V j]
  unfold mobile at t
  unfold Untouched at u
  simp only [t,u,inv_mul_cancel_left]

theorem tilted_compare (h : Straight p m a) (g : 0 ≤ β) (c : Continuous L) (t : mobile p m L)
    (b : Continuous f) (n : ∀ A, 0 ≤ f A) (w : Continuous W) (q : ∀ U, 0 ≤ W U)
    (u : Untouched p m W) (V : SU) (e : 6 * β * (m:ℝ) * (1-halfTrace V) ≤ K) :
    2 * exp (-K) * mass β (fun U => f (L U) * W U) ≤
      read β L W f (V^m)⁻¹ + read β L W f (V^m) := by
  have y (B : SU) : Integrable (fun U => f (L U)*W U*Torus.gauge β (bend p B m U)) (prior N) :=
    (((b.comp c).mul w).mul ((gauge_continuous β).comp
      (bend_cont p B m))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have l := tilted_turn h β c t b w u V⁻¹
  rw [inv_pow,inv_inv] at l
  rw [← tilted_turn h β c t b w u V,← l,← integral_add (y V) (y V⁻¹),mass,← integral_const_mul]
  apply integral_mono ((mass_int ((b.comp c).mul w) β).const_mul _) ((y V).add (y V⁻¹))
  intro U
  simp only [Pi.mul_apply,comp_apply,Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_left (gauge_pair h g V U e) (mul_nonneg (n (L U)) (q U))]

end Block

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
