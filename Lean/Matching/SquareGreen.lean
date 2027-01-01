import WilsonConvolution
/-!
# The two Green factors give the zero-mode-deleted inverse square Laplacian
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {m : ℕ+}

def square (x : Point m) : ℂ :=
  (∑ r : Fourier.Grid m, greenTerm r x / (stiffness r : ℂ)) / (m:ℂ)^3

def corr (x : Point m) := ∑ z, propagator (x-z) * propagator z

lemma laplace_square (x : Point m) : laplace square x = propagator x := by
  unfold square
  rw [laplace_div,laplace_sum (fun r y => greenTerm r y / (stiffness r:ℂ))]
  refine congrArg (· / (m:ℂ)^3) (sum_congr rfl fun r _ => ?_)
  rw [laplace_div,laplace_term]
  by_cases h : r = 0
  · simp [greenTerm,(stiff_zero _).mpr h]
  · rw [if_neg h,sub_zero]; rfl

lemma square_sum (m : ℕ+) : ∑ x : Point m, square x = 0 := by
  unfold square
  rw [← sum_div,sum_comm]
  simp only [← sum_div,green_term_sum,zero_div,sum_const_zero]

lemma laplace_corr (x : Point m) : laplace corr x = propagator x := by
  have e (z : Point m) :
      laplace (fun y => propagator (y-z) * propagator z) x =
        laplace propagator (x-z) * propagator z := by
    rw [laplace,laplace,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [show x+stepVec m a-z = x-z+stepVec m a by abel,
        show x-stepVec m a-z = x-z-stepVec m a by abel]
    ring
  unfold corr
  rw [laplace_sum (fun z y => propagator (y-z) * propagator z)]
  simp only [e,laplace_green,sub_eq_zero,sub_mul,sum_sub_distrib,← mul_sum,green_sum,
    mul_zero,sub_zero]
  simp

lemma corr_sum (m : ℕ+) : ∑ x : Point m, corr x = 0 := by
  have e (z : Point m) : ∑ x, propagator (x-z) = 0 := by
    rw [← Equiv.sum_comp (Equiv.addRight z) (fun x => propagator (x-z))]
    simpa using green_sum m
  unfold corr
  rw [sum_comm]
  simp only [← sum_mul,e,zero_mul,sum_const_zero]

lemma corr_square (x : Point m) : corr x = square x := by
  have e (y : Point m) : laplace (fun z => corr z - square z) y = 0 := by
    rw [← sub_self (propagator y)]
    conv_rhs =>
      lhs
      rw [← laplace_corr]
    conv_rhs =>
      rhs
      rw [← laplace_square]
    rw [laplace,laplace,laplace,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  exact sub_eq_zero.mp (Fourier.harmonic e (by rw [sum_sub_distrib,corr_sum,square_sum,sub_zero]) x)

theorem scalar_pair (x y : Point m) :
    ∑ z, (scalar (z-x):ℂ) * scalar (z-y) = square (x-y) := by
  rw [← corr_square,corr]
  symm
  refine Fintype.sum_equiv (Equiv.addRight y) _ _ ?_
  intro z
  simp only [Equiv.coe_addRight,add_sub_cancel_right,scalar_real]
  rw [show z+y-x = - (x-y-z) by abel,green_even]

theorem double_square (i j : Axis) (x : Point m) :
    (doubleGreen i j x : ℂ) =
      (square x - square (x-stepVec m j)) -
      (square (x+stepVec m i) - square (x+stepVec m i-stepVec m j)) := by
  unfold doubleGreen Fourier.potential
  push_cast
  have a (v : Point m) : ∑ z, (scalar (z-v):ℂ) * scalar z = square v := by
    simpa using scalar_pair v 0
  simp only [zero_add,sub_mul,mul_sub,sum_sub_distrib,a,scalar_pair,sub_zero]
  ring

#print axioms corr_square
#print axioms double_square

end YMCS.Torus.ParityClover.Grid.Cube
end
