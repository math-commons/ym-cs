import StripCutWordBandEventL2WilsonDispTwistFisherConcavity
/-! The Wilson factor contributes at most the bare action budget to the midpoint deficit. -/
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

lemma multiply {w x y z b : ℝ} (r : 0 ≤ w) (l : 0 ≤ x) (q : 0 ≤ b) :
    (1-b)*(w*x) - w*shortfall x y z ≤ exp (-b)*w*(√y*√z) := by
  have f := shortfall_bound (g:=x) (y:=y) (z:=z) r
  have a := mul_le_mul_of_nonneg_left f (exp_pos (-b)).le
  have t := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-b)) (mul_nonneg r l)
  have c := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr q))
    (mul_nonneg r (show 0 ≤ shortfall x y z from le_max_right _ _))
  linarith only [a,t,c]

lemma product (h : Model β F L μ) (s : Straight p d a) (g : 0 ≤ β)
    (V : SU) (U : Field N) :
    (1-Block.priceAt β d V)*liftWeight β F U - Conditional.weight β U*curvature F p d V U ≤
      √(liftWeight β F (bend p V d U))*√(liftWeight β F (bend p V⁻¹ d U)) := by
  have t : exp (-Block.priceAt β d V)*Conditional.weight β U ≤
      √(Conditional.weight β (bend p V d U)) * √(Conditional.weight β (bend p V⁻¹ d U)) := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow (√(Conditional.weight β (bend p V d U))),
      Real.sq_sqrt (Conditional.weight_pos _ _).le,Real.sq_sqrt (Conditional.weight_pos _ _).le]
    exact midpoint s g V U
  unfold liftWeight curvature
  rw [Real.sqrt_mul (Conditional.weight_pos β (bend p V d U)).le,
    Real.sqrt_mul (Conditional.weight_pos β (bend p V⁻¹ d U)).le]
  refine (multiply (Conditional.weight_pos _ _).le (h.nn _) (Block.priceAt_nn g d V)).trans ?_
  rw [mul_mul_mul_comm (√(Conditional.weight β (bend p V d U)))]
  exact mul_le_mul_of_nonneg_right t (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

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
