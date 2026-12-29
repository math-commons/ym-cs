import StripCutWordBandEventL2WilsonDispTwistWilson
/-! The unnormalized expectation of a nonnegative observable is controlled by the two rotated expectations. -/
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
variable {p : ℕ → Site N × Axis} {V : SU} {x : Site N} {a : Axis}

def mobile (p : ℕ → Site N × Axis) (m : ℕ) (L : Field N → SU) :=
  ∀ V U, L (bend p V m U) = V^m * L U

def reading (β : ℝ) (L : Field N → SU) (f : SU → ℝ) (Q : SU) :=
  mass β fun U => f (Q * L U)

theorem turn_read (h : Straight p m a) (β : ℝ) {L : Field N → SU}
    (c : Continuous L) (t : mobile p m L)
    {f : SU → ℝ} (b : Continuous f) (V : SU) :
    (∫ U, f (L U) * Torus.gauge β (bend p V m U) ∂prior N) = reading β L f (V^m)⁻¹ := by
  unfold reading
  have j : Continuous (fun U => f ((V^m)⁻¹ * L U)) := b.comp (continuous_const.mul c)
  rw [← mass_bend h β V j]
  unfold mobile at t
  simp only [t,inv_mul_cancel_left]

theorem compare (h : Straight p m a) (g : 0 ≤ β) {L : Field N → SU}
    (c : Continuous L) (t : mobile p m L)
    {f : SU → ℝ} (b : Continuous f) (n : ∀ A, 0 ≤ f A) (V : SU)
    {K : ℝ} (e : 6 * β * (m:ℝ) * (1-halfTrace V) ≤ K) :
    2 * exp (-K) * mass β (f ∘ L) ≤ reading β L f (V^m)⁻¹ + reading β L f (V^m) := by
  have q (W : SU) : Integrable (fun U => f (L U)*Torus.gauge β (bend p W m U)) (prior N) :=
    ((b.comp c).mul ((gauge_continuous β).comp
      (bend_cont p W m))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have l := turn_read h β c t b V⁻¹
  rw [inv_pow,inv_inv] at l
  rw [← turn_read h β c t b V,← l,← integral_add (q V) (q V⁻¹),mass,← integral_const_mul]
  apply integral_mono ((mass_int (b.comp c) β).const_mul _) ((q V).add (q V⁻¹))
  intro U
  simp only [comp_apply,Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_left (gauge_pair h g V U e) (n (L U))]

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
