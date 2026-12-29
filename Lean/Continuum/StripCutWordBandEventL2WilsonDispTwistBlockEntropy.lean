import StripCutWordBandEventL2WilsonDispTwistBlockConvex
/-! Any marginal density witnessing this event must pay linear relative entropy at the chosen rate. -/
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

open Conditional
variable {μ ν : Measure X} {S : Set X} {f : X → ℝ} {u r s : ℝ} {M : ℕ}

def entropy (μ : Measure X) (f : X → ℝ) := ∫ x, phi (f x) ∂μ

theorem entropy_event [IsFiniteMeasure μ] (d : Conditional.Comparison μ ν f)
    (h : MeasurableSet S) (b : ℝ) :
    b * ν.real S - exp b * μ.real S ≤ entropy μ f := by
  have t : IntegrableOn (fun x => b * f x) S μ :=
    ((d.mem.integrable (by norm_num)).const_mul b).integrableOn
  have v : IntegrableOn (fun _ => exp b) S μ := (integrable_const _).integrableOn
  have l : 0 ≤ᵐ[μ] fun x => phi (f x) := d.nn.mono fun _ e => phi_nonneg e
  refine le_trans ?_ (setIntegral_le_integral (s:=S) (phi_int d) l)
  have a : (∫ x in S, b * f x - exp b ∂μ) ≤ ∫ x in S, phi (f x) ∂μ := by
    exact integral_mono_ae (t.sub v) (phi_int d).integrableOn
      (ae_restrict_of_ae (d.nn.mono fun _ e => tangent e b))
  rw [integral_sub t v,integral_const_mul,d.event h,setIntegral_const,smul_eq_mul,mul_comm (μ.real S)] at a
  exact a

theorem Separated.information [IsFiniteMeasure μ] (h : Separated μ ν S u r M)
    (p : 0 ≤ r) (d : Conditional.Comparison μ ν f) :
    (M:ℝ)*r*u - 1 ≤ entropy μ f := by
  refine le_trans ?_ (entropy_event d h.meas ((M:ℝ)*r))
  exact sub_le_sub (mul_le_mul_of_nonneg_left h.big (by positivity)) h.small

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
