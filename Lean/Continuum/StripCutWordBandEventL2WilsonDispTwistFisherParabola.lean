import StripCutWordBandEventL2WilsonDispTwistFisherClass
/-! A one-dimensional sufficient estimate allowing zero likelihoods and variable supporting parabolas. -/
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


def Supports (r E : ℝ → ℝ) (x : ℝ) :=
  0 ≤ E x ∧ ∃ (v b : ℝ), 0 ≤ b ∧ r x*(x*v + 2*b) ≤ E x ∧
    ∀ y : ℝ, |y| ≤ 1 → r x * exp (v*(y-x) - b*(y-x)^2) ≤ r y

lemma displacement (Q G : SU) :
    (halfTrace (Q*G)-halfTrace G)^2 ≤ 2*(1-halfTrace Q) := by
  have t := chord (Q*G) G
  have e : halfTrace ((Q*G)⁻¹*G) = halfTrace Q := by
    rw [mul_inv_rev]
    simpa only [inv_inv,trace_inv] using half_conj G⁻¹ Q⁻¹
  rw [e] at t
  rw [t0 (Q*G),t0 G]
  linarith only [t,sq_nonneg (w1 (Q*G)-w1 G),sq_nonneg (w2 (Q*G)-w2 G),
    sq_nonneg (w3 (Q*G)-w3 G)]

lemma gm {x y z a b : ℝ} (h : 0 ≤ y) (j : 0 ≤ z)
    (p : x*exp a ≤ y) (q : x*exp b ≤ z) (e : 0 ≤ x) :
    x*(1+(a+b)/2) ≤ √y*√z := by
  refine (mul_le_mul_of_nonneg_left (show 1+(a+b)/2 ≤ exp ((a+b)/2) by
    linarith only [Real.add_one_le_exp ((a+b)/2)]) e).trans ?_
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,mul_pow,Real.sq_sqrt h,Real.sq_sqrt j,← Real.exp_nat_mul]
  norm_num
  rw [show 2*((a+b)/2) = a+b by ring,Real.exp_add]
  linarith only [mul_le_mul p q (mul_nonneg e (exp_pos _).le) h]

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
