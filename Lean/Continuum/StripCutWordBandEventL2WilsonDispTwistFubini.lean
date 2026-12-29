import StripCutWordBandEventL2WilsonDispTwistCompare
/-! Averaging the rotated holonomy over Haar erases the original field and leaves the Wilson partition integral. -/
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
variable {L : Field N → SU} {f : SU → ℝ}

lemma read_nn (β : ℝ) (n : ∀ A, 0 ≤ f A) (Q : SU) :
    0 ≤ reading β L f Q := integral_nonneg fun _ => mul_nonneg (n _) (exp_pos _).le

lemma product_cont (β : ℝ) (c : Continuous L) (b : Continuous f) :
    Continuous fun y : SU × Field N => f (y.1 * L y.2) * Torus.gauge β y.2 :=
  (b.comp (continuous_fst.mul (c.comp continuous_snd))).mul
    ((gauge_continuous β).comp continuous_snd)

lemma read_cont (β : ℝ) (c : Continuous L) (b : Continuous f) :
    Continuous (reading β L f) := by
  have h := continuous_parametric_integral_of_continuous (μ:=prior N)
    (f:=fun Q U => f (Q * L U) * Torus.gauge β U)
    (product_cont β c b) (isCompact_univ (X:=Field N))
  rw [Measure.restrict_univ] at h
  exact h

theorem mean_read (β : ℝ) (c : Continuous L) (b : Continuous f) :
    (∫ Q, reading β L f Q ∂Torus.haar) =
      (∫ A, f A ∂Torus.haar) * ∫ U, Torus.gauge β U ∂prior N := by
  letI := Vacuum.Slice.right_haar
  unfold reading mass
  rw [integral_integral_swap,← integral_const_mul]
  · refine integral_congr_ae (.of_forall fun U => ?_)
    dsimp only
    rw [integral_mul_const,integral_mul_right_eq_self]
  exact (product_cont β c b).integrable_of_hasCompactSupport (.of_compactSpace _)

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
