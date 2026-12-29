import StripCutWordBandEventL2WilsonDispTwistEnergy
/-! For the Wilson weight a two-sided path deformation costs at most a bounded exponential factor. -/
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

lemma exp_pair {x y z : ℝ} (h : 2*z ≤ x+y) : 2*exp z ≤ exp x + exp y := by
  have a := add_one_le_exp (x-z)
  have b := add_one_le_exp (y-z)
  have q : 2 ≤ exp (x-z)+exp (y-z) := by linarith only [h,a,b]
  rw [Real.exp_sub,Real.exp_sub,← add_div] at q
  exact (le_div_iff₀ (exp_pos z)).mp q

theorem gauge_pair (h : Straight p m a) (b : 0 ≤ β) (V : SU) (U : Field N)
    {K : ℝ} (e : 6 * β * (m:ℝ) * (1-halfTrace V) ≤ K) :
    2 * exp (-K) * Torus.gauge β U ≤
      Torus.gauge β (bend p V m U) + Torus.gauge β (bend p V⁻¹ m U) := by
  unfold Torus.gauge
  rw [mul_assoc,← Real.exp_add]
  apply exp_pair
  linarith only [e,mul_le_mul_of_nonneg_left (energy_pair h V U) b]

def mass (β : ℝ) (f : Field N → ℝ) := ∫ U, f U * Torus.gauge β U ∂prior N

lemma mass_int {f : Field N → ℝ} (b : Continuous f) (β : ℝ) :
    Integrable (fun U => f U * Torus.gauge β U) (prior N) :=
  (b.mul (gauge_continuous β)).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma mass_bend (h : Straight p m a) (β : ℝ) (V : SU) {f : Field N → ℝ} (b : Continuous f) :
    (∫ U, f (bend p V m U) * Torus.gauge β (bend p V m U) ∂prior N) = mass β f :=
  bend_integral h.simple V _ (b.mul (gauge_continuous β))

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
