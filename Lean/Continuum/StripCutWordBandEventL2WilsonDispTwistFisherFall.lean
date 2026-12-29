import StripCutWordBandEventL2WilsonDispTwistFisherMidpoint
/-! Multiplicative loss of the tilt or a return from one of the two bent fields. -/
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

def lossSet (F : Field N → ℝ) (p : ℕ → Site N × Axis) (d : ℕ) (V : SU) :=
  {U | 16*F (bend p V d U)*F (bend p V⁻¹ d U) < F U ^ 2}

lemma loss_meas (m : Measurable F) (p : ℕ → Site N × Axis) (d : ℕ) (V : SU) :
    MeasurableSet (lossSet F p d V) :=
  measurableSet_lt ((measurable_const.mul (m.comp (bend_cont _ _ _).measurable)).mul
    (m.comp (bend_cont _ _ _).measurable)) (m.pow_const 2)

lemma recovery (h : Model β F L μ) (s : Straight p d a) (g : 0 ≤ β)
    (q : Block.priceAt β d V ≤ 1/2) (U : Field N) (z : U ∉ lossSet F p d V) :
    liftWeight β F U ≤ 4 * (liftWeight β F (bend p V d U) + liftWeight β F (bend p V⁻¹ d U)) := by
  have t : F U ^ 2 ≤ 16*F (bend p V d U)*F (bend p V⁻¹ d U) := le_of_not_gt z
  have b := mul_le_mul (cheap s g q U) t (sq_nonneg _) (mul_nonneg
    (Conditional.weight_pos _ _).le (Conditional.weight_pos _ _).le)
  have r := add_nonneg (h.ok.nn (bend p V d U)) (h.ok.nn (bend p V⁻¹ d U))
  apply le_of_sq_le_sq _ (by positivity)
  have y := sq_nonneg (liftWeight β F (bend p V d U) - liftWeight β F (bend p V⁻¹ d U))
  unfold liftWeight at *
  linarith only [b,y]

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
