import StripCutWordBandEventL2WilsonDispTwistCondTilt
/-! Exact phase loss on a restricted event, normalized by the partition integrals. -/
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
namespace Conditional
variable {k : ℤ}

def pairedCost (β : ℝ) (k : ℤ) (S : Set (Field N)) :=
  (norm0 N β / ‖Torus.Z N β k‖^2) * charged β k S

lemma paired_point (β : ℝ) (k : ℤ) (U : Field N) :
    weight β U * (realTilt β k U ^ 2 + imagTilt β k U ^ 2) =
      norm0 N β / ‖Torus.Z N β k‖^2 * Torus.paired β k U := by
  have h (z : ℂ) : z.re^2 + z.im^2 = ‖z‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  rw [realTilt,imagTilt,h,tilt,norm_div,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (norm_pos N β),Torus.paired,weight,div_pow]
  have q := (norm_pos N β).ne'
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  field_simp [q]

theorem paired_split (β : ℝ) (k : ℤ) {S : Set (Field N)} (h : MeasurableSet S) :
    (∫ U in S, realTilt β k U ^ 2 ∂pureLaw N β) +
      (∫ U in S, imagTilt β k U ^ 2 ∂pureLaw N β) = pairedCost β k S := by
  rw [← integral_add (real_mem N β k).integrable_sq.integrableOn
      (imag_mem N β k).integrable_sq.integrableOn,
    pure_integral β h,pairedCost,charged,← integral_const_mul]
  exact integral_congr_ae (.of_forall (paired_point β k))

end Conditional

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
