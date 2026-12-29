import StripCutWordBandEventL2WilsonDispTwistFisherMidpoint
import StripCutWordBandEventL2WilsonDispTwistFisherCompose
/-! The pure Wilson Hellinger cost admits a pointwise midpoint comparison. -/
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

lemma wilson_ok (N : Shape) (β : ℝ) : DensityOK (Conditional.weight (N:=N) β) := by
  refine ⟨(Conditional.weight_cont _ _).measurable,fun U => (Conditional.weight_pos _ U).le,?_⟩
  unfold Conditional.weight
  rw [integral_div]
  exact div_self (norm_pos N β).ne'

lemma opposite (s : Simple p d) (V : SU) :
    bend p (V^2) d ∘ bend p V⁻¹ d = bend p V d := by
  rw [← bend_comp s (V^2) V⁻¹ ((Commute.refl V).inv_right.pow_left 2)]
  group

lemma mid_upper (s : Straight p d a) (g : 0 ≤ β) (V : SU) (U : Field N) :
    shift (Conditional.weight β) (bend p (V^2) d) (bend p V⁻¹ d U) ≤
      Conditional.weight β (bend p V d U) + Conditional.weight β (bend p V⁻¹ d U) -
      2*exp (-Block.priceAt β d V)*Conditional.weight β U := by
  have w := congrFun (opposite s.simple V) U
  rw [comp_apply] at w
  have x := Conditional.weight_pos β (bend p V d U)
  have y := Conditional.weight_pos β (bend p V⁻¹ d U)
  have m := Real.sq_sqrt x.le
  have l := Real.sq_sqrt y.le
  have t : exp (-Block.priceAt β d V)*Conditional.weight β U ≤
      √(Conditional.weight β (bend p V d U)) * √(Conditional.weight β (bend p V⁻¹ d U)) := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow (√(Conditional.weight β (bend p V d U))),m,l]
    exact midpoint s g V U
  rw [shift,w]
  linarith only [m,l,t]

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
