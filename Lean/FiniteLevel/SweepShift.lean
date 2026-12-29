import SweepProduct
/-!
# Centering keeps the variance, displacement and block dependence unchanged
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
def middle (ν : Measure X) (w : X → ℝ) (f : X → ℂ) :=
  (∫ x, (w x : ℂ) * f x ∂ν) / (∫ x, w x ∂ν : ℝ)

def off (f : X → ℂ) (q : ℂ) (x : X) := f x - q

omit [T2Space X] in
lemma translate (cw : Continuous w) (cf : Continuous f) (q : ℂ) :
    spread ν w (off f q) = spread ν w f := by
  have d : Continuous (off f q) := cf.sub continuous_const
  have t := independent (ν:=ν) cw d d rfl
  simp only [two,off,sub_sub_sub_cancel_right] at t
  have y := independent (ν:=ν) cw cf cf rfl
  unfold two at y
  linarith only [t,y]

omit [T2Space X] [SecondCountableTopology X] in
lemma positive (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ) :
    0 < ∫ x, w x ∂ν := by
  rw [integral_pos_iff_support_of_nonneg (fun _ => (p _).le) (continuous_int cw),
    Function.support_eq_univ (fun _ => (p _).ne')]
  exact z

omit [T2Space X] [SecondCountableTopology X] in
theorem zero_mean (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ)
    (cf : Continuous f) :
    (∫ x, (w x : ℂ) * off f (middle ν w f) x ∂ν) = 0 := by
  have i : Integrable (fun x => (w x : ℂ) * f x) ν :=
    ((Complex.continuous_ofReal.comp cw).mul cf).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have j : Integrable (fun x => (w x : ℂ)) ν :=
    (Complex.continuous_ofReal.comp cw).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [off,mul_sub]
  rw [integral_sub i (j.mul_const _),integral_mul_const,integral_complex_ofReal,middle,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (positive cw p z).ne'),sub_self]

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X] [IsFiniteMeasure ν]
    [BorelSpace X] [TopologicalSpace X] in
lemma centered_spread (h : (∫ x, (w x : ℂ) * f x ∂ν) = 0) :
    spread ν w f = (∫ x, w x ∂ν) * ∫ x, w x * ‖f x‖^2 ∂ν := by
  rw [spread,h,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero]

end Sweep

#print axioms Sweep.translate
#print axioms Sweep.positive
#print axioms Sweep.zero_mean
#print axioms Sweep.centered_spread

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
