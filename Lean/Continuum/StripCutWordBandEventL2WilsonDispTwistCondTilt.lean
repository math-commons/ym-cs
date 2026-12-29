import StripCutWordBandEventL2WilsonDispTwistCondPure
/-! Only the real part of the normalized complex determinant is used in a spatial event. Its imaginary part is retained separately for the second moment. -/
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

def tilt (β : ℝ) (k : ℤ) (U : Field N) : ℂ :=
  norm0 N β * Torus.determinant k U / Torus.Z N β k

def realTilt (β : ℝ) (k : ℤ) (U : Field N) := (tilt β k U).re
def imagTilt (β : ℝ) (k : ℤ) (U : Field N) := (tilt β k U).im

lemma tilt_cont (N : Shape) (β : ℝ) (k : ℤ) : Continuous (tilt (N:=N) β k) :=
  (continuous_const.mul (determinant_continuous k)).div_const _

lemma real_mem (N : Shape) (β : ℝ) (k : ℤ) :
    MemLp (realTilt β k) 2 (pureLaw N β) := by
  have c : Continuous (realTilt (N:=N) β k) := Complex.continuous_re.comp (tilt_cont N β k)
  exact (memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr
    ((c.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))

lemma imag_mem (N : Shape) (β : ℝ) (k : ℤ) :
    MemLp (imagTilt β k) 2 (pureLaw N β) := by
  have c : Continuous (imagTilt (N:=N) β k) := Complex.continuous_im.comp (tilt_cont N β k)
  exact (memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr
    ((c.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))

lemma scale_tilt (β : ℝ) (k : ℤ) (U : Field N) :
    weight β U * tilt β k U = Torus.density β k U / Torus.Z N β k := by
  rw [weight,Complex.ofReal_div,tilt,Torus.density,← mul_div_assoc,← mul_assoc,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_pos N β).ne')]

theorem event_tilt (β : ℝ) (k : ℤ) {S : Set (Field N)} (h : MeasurableSet S) :
    (∫ U in S, realTilt β k U ∂pureLaw N β) = testCharge β k S := by
  rw [pure_integral β h,testCharge,← integral_div]
  refine Eq.trans ?_ (integral_re (μ:=(prior N).restrict S)
    (((density_integrable (N:=N) β k).div_const (Torus.Z N β k)).integrableOn))
  exact integral_congr_ae (.of_forall fun U => by
    change weight β U * realTilt β k U = (Torus.density β k U / Torus.Z N β k).re
    simpa only [realTilt,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      using congrArg Complex.re (scale_tilt β k U))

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
