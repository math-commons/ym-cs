import StripCutWordBandEventL2WilsonDispTwistBlockVariation
/-! An exact second difference formula that keeps the test function fixed in field coordinates. -/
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

theorem variation_eq (β : ℝ) (k : ℤ) (h : Straight p d a)
    (c : Continuous L) (w : mobile p d L) (n : ℕ) (V : SU) :
    variation β k p d L n V =
      2 * readProfile β k L n 1 -
        (readProfile β k L n (V^d)⁻¹ + readProfile β k L n (V^d)) := by
  have b : Integrable (fun U => profile n (L U) * rho β k U) (prior N) :=
    (((profile_cont n).comp c).mul (rho_cont _ _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have y (A : SU) : Integrable (fun U => profile n (L U) * rho β k (bend p A d U)) (prior N) :=
    (((profile_cont n).comp c).mul ((rho_cont _ _ _).comp
      (bend_cont _ _ _))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have z : Integrable (fun U => profile n (L U) * rho β k (bend p V d U) +
      profile n (L U) * rho β k (bend p V⁻¹ d U)) (prior N) := (y V).add (y V⁻¹)
  have e := rotate_profile β k h c w n V⁻¹
  rw [inv_pow,inv_inv] at e
  unfold variation
  simp only [delta,mul_sub,mul_add,mul_left_comm _ (2:ℝ)]
  rw [integral_sub (b.const_mul 2) z,integral_add (y V) (y V⁻¹),e,
    rotate_profile β k h c w n V,integral_const_mul]
  simp only [readProfile,one_mul]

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
