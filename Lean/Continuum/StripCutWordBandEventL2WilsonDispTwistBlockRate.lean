import StripCutWordBandEventL2WilsonDispTwistBlockLower
import StripCutWordBandEventL2WilsonDispTwistBlockBound
/-! Separate the probability cost per strip from the number of strips tested. -/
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

variable {μ ν : Measure X} {S : Set X} {u r s : ℝ} {M : ℕ}

structure Separated (μ ν : Measure X) (S : Set X) (u r : ℝ) (M : ℕ) : Prop where
  meas : MeasurableSet S
  amp : 0 < u
  big : u ≤ ν.real S
  small : exp ((M:ℝ)*r) * μ.real S ≤ 1

lemma Separated.mono (h : Separated μ ν S u r M) (b : s ≤ r) :
    Separated μ ν S u s M :=
  ⟨h.meas,h.amp,h.big,(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg M))) measureReal_nonneg).trans h.small⟩

lemma rate (h : exp (s*((M:ℝ)*u)) * μ.real S ≤ Block.factor K ^ M) :
    exp ((M:ℝ)*(s*u - Real.log (Block.factor K))) * μ.real S ≤ 1 := by
  rw [mul_sub,Real.exp_sub,Real.exp_nat_mul (Real.log (Block.factor K)),Real.exp_log (factor_pos _),div_mul_eq_mul_div,
    div_le_one (pow_pos (factor_pos _) M),show (M:ℝ)*(s*u) = s*((M:ℝ)*u) by ring]
  exact h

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
