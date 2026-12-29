import SweepProjection
/-!
# One conditional refresh contracts the residual by the chi-squared divergence
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

namespace Sweep
open Jump Jump.Exchange Variance
variable (B C : Blocks Unit X)
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
  [SecondCountableTopology X] {ν : Measure X} [IsFiniteMeasure ν]
  {w : X → ℝ} {f g : X → ℂ}
variable (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ)
include cw p z

theorem decay (a : Valid B ν) (cf : Continuous f) (d : Reads B f) :
    spread ν w (avg B ν w f) ≤ chi B ν w * spread ν w f := by
  let q := middle ν w f
  let h := off f q
  let u := avg B ν w h
  have ch : Continuous h := cf.sub continuous_const
  have cu : Continuous u := smooth B cw p z ch
  have z₁ : (∫ x, (w x : ℂ) * h x ∂ν) = 0 := zero_mean cw p z cf
  have z₂ : (∫ x, (w x : ℂ) * u x ∂ν) = 0 := (mean B cw p z a ch).trans z₁
  have e : Stays B u := fun t => B.mean_same h () t.1 t.2
  have v : Reads B h := by
    intro t
    simp only [h,off,d t]
  have y := covariance B cw p z a ch cu v e z₁
  have r : bilinear ν w u h = (∫ x, w x * ‖u x‖^2 ∂ν) := projection B cw p z a ch
  rw [r] at y
  have t : 0 ≤ (∫ x, w x * ‖u x‖^2 ∂ν) :=
    integral_nonneg fun x => mul_nonneg (p x).le (sq_nonneg _)
  have b : 0 ≤ chi B ν w * (∫ x, w x * ‖h x‖^2 ∂ν) := by
    apply mul_nonneg
    · exact integral_nonneg fun x => div_nonneg (sq_nonneg _) (marginal_pos B cw p z x).le
    exact integral_nonneg fun x => mul_nonneg (p x).le (sq_nonneg _)
  have l : (∫ x, w x * ‖u x‖^2 ∂ν) ≤ chi B ν w * (∫ x, w x * ‖h x‖^2 ∂ν) := by
    rcases t.eq_or_lt with t|t
    · exact t ▸ b
    exact le_of_mul_le_mul_left (by linarith only [y]) t
  rw [← translate cw (smooth B cw p z cf) q,← avg_shift B cw p z cf,
    ← translate cw cf q,centered_spread z₁,centered_spread z₂,mul_left_comm (chi B ν w)]
  exact mul_le_mul_of_nonneg_left l (positive cw p z).le

theorem poincare (a : Valid B ν) (cf : Continuous f) (d : Reads B f)
    (c : chi B ν w < 1) :
    spread ν w f ≤ loss B ν w f / (1-chi B ν w) := by
  rw [le_div_iff₀ (sub_pos.mpr c)]
  linarith only [drop B cw p z a cf,decay B cw p z a cf d]

end Sweep

#print axioms Sweep.decay
#print axioms Sweep.poincare

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
