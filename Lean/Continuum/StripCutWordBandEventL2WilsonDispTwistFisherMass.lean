import StripCutWordBandEventL2WilsonDispTwistFisherBudget
/-! Uniformly positive tilted mass on the second difference event. -/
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
namespace Fisher
open Conditional Block
variable {k : ℤ}

variable {p : ℕ → Site N × Axis} {a : Axis} {V : SU}
variable {F H : Field N → ℝ} {L : Field N → SU} {μ : Measure SU}
variable {T S : Field N → Field N} {u : ℝ}

theorem Signal.fall (y : Signal μ d n u C V) (h : Model β F L μ)
    (s : Straight p d a) (c : Measurable L) (t : mobile p d L)
    (g : 0 ≤ β) (q : Block.priceAt β d V ≤ 1/2) :
    u/2 ≤ lost β F p d V := by
  have r : Measurable (fun U => profile n (L U)) := (profile_cont n).measurable.comp c
  have e := h.ok.finite.indicator (loss_meas h.meas p d V)
  have f (W : SU) : Integrable (fun U => profile n (L U) * liftWeight β F
      (bend p W d U)) (prior N) :=
    test_int (h.ok.comp (preserve_bend s.simple W)) r (fun _ => (exp_pos _).le)
      (fun _ => profile_le _ _)
  have w : Integrable (fun U => profile n (L U)*liftWeight β F (bend p V d U) +
      profile n (L U)*liftWeight β F (bend p V⁻¹ d U)) (prior N) := (f V).add (f V⁻¹)
  have b := integral_mono (test_int h.ok r (fun _ => (exp_pos _).le)
      (fun _ => profile_le _ _)) (e.add (w.const_mul 4))
      (pointwise h s g q n)
  simp only [Pi.add_apply] at b
  rw [integral_add e (w.const_mul 4),integral_const_mul,
    integral_add (f V) (f V⁻¹),integral_indicator (loss_meas h.meas p d V),
    rotated h s.simple c t,rotated h s.simple c t,inv_pow,inv_inv] at b
  have j := y.baseline
  rw [h.mean] at j
  simp only [one_mul] at j
  unfold lost
  linarith only [b,y.quiet,j]

end Fisher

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
