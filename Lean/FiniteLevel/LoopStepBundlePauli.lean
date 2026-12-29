import LoopStepBundleSwap
/-!
# Pauli covariance and matched column generators
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Bundle
open scoped Kronecker

def t : Fin 3 → Block :=
    ![!![0,1;-1,0], !![0,Complex.I;Complex.I,0], !![Complex.I,0;0,-Complex.I]]

def g : Mat := ∑ a, (t a) ⊗ₖ (t a)
def total (a : Fin 3) : Mat := (t a ⊗ₖ (1:Block)) + ((1:Block) ⊗ₖ t a)
def gen : Mat := g - (3:ℂ) • (1:Mat)

lemma t_sq (a : Fin 3) : t a * t a = -1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [t, mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

lemma g_eq : g = (1 : Mat) - (2:ℂ) • exchange := by
  ext ⟨i,j⟩ ⟨p,q⟩
  fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
    norm_num [g,t,Fin.sum_univ_succ,exchange,Matrix.one_apply,Complex.I_mul_I]

lemma total_exchange (a : Fin 3) : exchange * total a = total a * exchange := by
  unfold total
  rw [mul_add,add_mul,twist,twist,add_comm]

lemma total_sq (a : Fin 3) :
    total a * total a = (2:ℂ) • ((t a ⊗ₖ t a)-(1:Mat)) := by
  unfold total
  simp only [mul_add,add_mul,← mul_kronecker_mul,t_sq,Matrix.one_mul,Matrix.mul_one]
  rw [show (-1 : Block) = (-1:ℂ) • (1:Block) by simp,smul_kronecker,kronecker_smul]
  simp only [one_kronecker_one,neg_one_smul,two_smul]
  abel

lemma casimir : ∑ a, total a * total a = (2:ℂ) • gen := by
  simp_rw [total_sq]
  rw [← Finset.smul_sum,sum_sub_distrib]
  simp [gen,g,← Nat.cast_smul_eq_nsmul ℂ]

end Bundle
end Step

#print axioms Step.Bundle.t_sq
#print axioms Step.Bundle.g_eq
#print axioms Step.Bundle.total_exchange
#print axioms Step.Bundle.total_sq
#print axioms Step.Bundle.casimir

end YMCS.Torus.WilsonLoop.Time
