import LoopTimeChargeLine
import CellRotate
/-!
# A proper cyclic permutation preserves the determinant exactly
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Torus.Rigid WilsonFree

def cycle : Rigid.Order := Equiv.swap 0 2 * Equiv.swap 1 2

lemma cyclicSpin : ∃ (S R : Rigid.Two), S * R = 1 ∧
    ∀ i, S * gamma i = Rigid.change false (gamma (cycle i)) * S := by
  let A := gamma 0 - gamma 2
  let B := gamma 1 - gamma 2
  obtain ⟨u,a⟩ := axis_swap 0 2 (by decide)
  obtain ⟨v,b⟩ := axis_swap 1 2 (by decide)
  have z (M : Rigid.Two) (h : M*M = 2) : M*((1/2:ℂ) • M) = 1 := by
    have q := h.trans one_add_one_eq_two.symm
    rw [mul_smul_comm,q,← two_smul ℂ (1 : Rigid.Two),smul_smul]
    norm_num
  refine ⟨A*B, ((1/2:ℂ) • B) * ((1/2:ℂ) • A),?_,?_⟩
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc B,z B v,Matrix.one_mul,z A u]
  intro i
  unfold A B cycle Rigid.change
  rw [Matrix.mul_assoc,b,← Matrix.mul_assoc,mul_neg,a]
  simp [Matrix.mul_assoc]

lemma cyclic_det (U : Field N) : (dirac (axisMap cycle U)).det = (dirac U).det := by
  obtain ⟨S,R,q,w⟩ := cyclicSpin
  have r : WilsonFree.spin (N ∘ cycle) S * WilsonFree.spin (N ∘ cycle) R = 1 :=
    by rw [spin_mul,q,spin_one]
  have u := congrArg Matrix.det r
  rw [det_mul,det_one] at u
  have y := congrArg Matrix.det (spin_map w U)
  rw [det_mul,det_mul,det_submatrix_equiv_self,mul_comm (partner false U).det] at y
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one u) y

end Charge

#print axioms Charge.cyclicSpin
#print axioms Charge.cyclic_det

end YMCS.Torus.WilsonLoop.Time
