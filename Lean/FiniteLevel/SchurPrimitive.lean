import SchurGaugeSection
/-!
# A periodic real primitive for every closed link field of zero mean
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus hiding face
open ProbabilityTheory MeasureTheory
variable {L : ℕ+} {β : ℝ}

def potential (f : Point L → ℝ) (x : Point L) := ∑ y, scalar (x-y) * f y

lemma potential_diff (f : Point L → ℝ) (x y : Point L) :
    stencil (potential f) x - stencil (potential f) y = f x - f y := by
  have e (u : Point L) :
      stencil (potential f) u = f u - ∑ z, 1/(L:ℝ)^3 * f z := by
    have g : stencil (potential f) u = ∑ z, stencil scalar (u-z) * f z := by
      simp only [stencil,potential,← sum_add_distrib,← sum_sub_distrib,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => sum_congr rfl fun i _ => ?_
      rw [show u + stepVec L i - z = u - z + stepVec L i by abel,
        show u - stepVec L i - z = u - z - stepVec L i by abel]
      ring
    rw [g]
    simp only [stencil_scalar,sub_mul,sub_eq_zero,ite_mul,zero_mul,one_mul,
      sum_sub_distrib,Fintype.sum_ite_eq]
  rw [e,e]
  abel

lemma commute_gradient (f : Point L → ℝ) (x : Point L) (i : Axis) :
    stencil (fun z => gradientAt f z i) x = gradientAt (stencil f) x i := by
  simp only [gradientAt,stencil,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [add_right_comm x (stepVec L j) (stepVec L i),show
    x - stepVec L j + stepVec L i = x + stepVec L i - stepVec L j by abel]
  abel

lemma real_harmonic (f : Point L → ℝ) (a : ∀ x, stencil f x = 0)
    (b : ∑ x, f x = 0) (x : Point L) : f x = 0 := by
  have d : ∀ z, laplace (fun y => (f y:ℂ)) z = 0 := by
    intro z
    have h := congrArg Complex.ofReal (a z)
    simpa only [laplace,stencil,Complex.ofReal_sum,Complex.ofReal_add,
      Complex.ofReal_sub,Complex.ofReal_zero,two_mul] using h
  simpa using harmonic d (by rw [← Complex.ofReal_sum,b,Complex.ofReal_zero]) x

theorem primitive (a : Links L ℝ) (g : ∀ x i j, face a x i j = 0)
    (s : ∀ i, ∑ x, a x i = 0) :
    ∃ f : Point L → ℝ, ∀ x i, a x i = gradientAt f x i := by
  let f := potential (divergence a)
  refine ⟨-f,fun x i => ?_⟩
  have r := real_harmonic (fun y => a y i + gradientAt f y i)
  have u (y : Point L) : stencil (fun z => a z i + gradientAt f z i) y = 0 := by
    have p : maxwell a y i = 0 := by simp [maxwell,g]
    rw [maxwell_formula] at p
    rw [show stencil (fun z => a z i + gradientAt f z i) y =
      stencil (fun z => a z i) y + stencil (fun z => gradientAt f z i) y by
      simp only [stencil,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by abel,commute_gradient]
    unfold gradientAt f
    rw [potential_diff]
    exact p
  have t : ∑ z, (a z i + gradientAt f z i) = 0 := by
    rw [sum_add_distrib,s]
    simp only [gradientAt,sum_sub_distrib]
    rw [Fintype.sum_equiv (Equiv.addRight (stepVec L i)) (fun z => f (z+stepVec L i)) f
      (fun _ => rfl),sub_self,zero_add]
  have w := r u t x
  simp only [gradientAt,Pi.neg_apply] at w ⊢
  linarith only [w]

#print axioms potential_diff
#print axioms commute_gradient
#print axioms real_harmonic
#print axioms primitive

end YMCS.Curvature.Block
