import StripCutWordBandEventL2WilsonDispTwistFisherStrong
import StripCutWordBandEventL2WilsonDispTwistBlockExcess
/-! Wilson controls the geometric mean of the two perturbed weights pointwise. -/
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

lemma midpoint (s : Straight p d a) (g : 0 ≤ β) (V : SU) (U : Field N) :
    (exp (-Block.priceAt β d V) * Conditional.weight β U)^2 ≤
      Conditional.weight β (bend p V d U) * Conditional.weight β (bend p V⁻¹ d U) := by
  unfold Conditional.weight Torus.gauge
  rw [← mul_div_assoc,div_pow,div_mul_div_comm,← sq,← Real.exp_add,
    sq,← Real.exp_add,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  unfold Block.priceAt
  linarith only [mul_le_mul_of_nonneg_left (energy_pair s V U) g]

lemma cheap (s : Straight p d a) (g : 0 ≤ β) (q : Block.priceAt β d V ≤ 1/2)
    (U : Field N) :
    (Conditional.weight β U / 2)^2 ≤
      Conditional.weight β (bend p V d U) * Conditional.weight β (bend p V⁻¹ d U) := by
  have b : 1/2 ≤ exp (-Block.priceAt β d V) := by
    linarith only [q,Real.add_one_le_exp (-Block.priceAt β d V)]
  refine le_trans (pow_le_pow_left₀ (half_pos (Conditional.weight_pos β U)).le ?_ 2) (midpoint s g V U)
  linarith only [mul_le_mul_of_nonneg_right b (Conditional.weight_pos β U).le]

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
