import StripCutWordBandEventL2WilsonDispTwistBlockValue
/-! Two-sided signed density defect tested against one unchanged strip profile. -/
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
variable {L : Field N → SU} {p : ℕ → Site N × Axis} {a : Axis}
variable {A B : ℕ} {q : SliceSpace A B → SU} {V : SU}

def delta (β : ℝ) (k : ℤ) (p : ℕ → Site N × Axis) (d : ℕ)
    (V : SU) (U : Field N) :=
  2*rho β k U - (rho β k (bend p V d U) + rho β k (bend p V⁻¹ d U))

def variation (β : ℝ) (k : ℤ) (p : ℕ → Site N × Axis) (d : ℕ)
    (L : Field N → SU) (n : ℕ) (V : SU) :=
  ∫ U, profile n (L U) * delta β k p d V U ∂prior N

lemma rotate_profile (β : ℝ) (k : ℤ) (h : Straight p d a)
    (c : Continuous L) (w : mobile p d L) (n : ℕ) (V : SU) :
    (∫ U, profile n (L U) * rho β k (bend p V d U) ∂prior N) =
      readProfile β k L n (V^d)⁻¹ := by
  have t : Continuous (fun U => profile n ((V^d)⁻¹*L U) * rho β k U) :=
    ((profile_cont n).comp (continuous_const.mul c)).mul (rho_cont _ _ _)
  refine Eq.trans ?_ (bend_integral h.simple V _ t)
  unfold mobile at w
  simp only [w,inv_mul_cancel_left]
  rfl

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
