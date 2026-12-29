import StripCutWordBandEventL2WilsonDispTwistSlice
/-! Localized paired-determinant bound on the actual cutoff event. The phase need not be controlled pointwise. -/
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
variable {k : ℤ}

def charged (β : ℝ) (k : ℤ) (S : Set (Field N)) :=
  (∫ U in S, Torus.paired β k U ∂prior N)

def testCharge (β : ℝ) (k : ℤ) (S : Set (Field N)) :=
  ((∫ U in S, Torus.density β k U ∂prior N) / Torus.Z N β k).re

theorem pair_event (β : ℝ) (k : ℤ) (S : Set (Field N)) :
    testCharge β k S ^ 2 * ‖Torus.Z N β k‖^2 ≤
      (∫ U in S, Torus.gauge β U ∂prior N) * charged β k S := by
  refine le_trans ?_ (Torus.common_kernel β k ((prior N).restrict S))
  let X := ∫ U in S, Torus.density β k U ∂prior N
  let z := Torus.Z N β k
  change (X/z).re ^ 2 * ‖z‖^2 ≤ ‖X‖^2
  rw [← mul_pow]
  apply sq_le_sq.mpr
  rw [abs_mul,abs_norm,abs_norm]
  refine (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)).trans ?_
  rw [← norm_mul]
  by_cases h : z = 0
  · simp [h]
  rw [div_mul_cancel₀ _ h]

lemma local_zero (β : ℝ) (S : Set (Field N)) :
    testCharge β 0 S * (∫ U, Torus.gauge β U ∂prior N) = ∫ U in S, Torus.gauge β U ∂prior N := by
  simp only [testCharge,zero_density,zero_z,integral_complex_ofReal,← Complex.ofReal_div,
    Complex.ofReal_re,div_mul_cancel₀ _ (z_pos N β).ne']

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
