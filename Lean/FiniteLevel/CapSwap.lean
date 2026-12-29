import CapSize
/-!
# Norm accounting for approximate commutation with unitary shifts
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open WilsonFree.Layers
open Vacuum (defect)
variable {U : Field N} {ε : ℝ}

def Swap (A B : Kernel N) (t : ℝ) := ‖A * B - B * A‖ ≤ t

variable {A B C : Kernel N} {t u : ℝ}

lemma Swap.flip (h : Swap A B t) : Swap B A t := (norm_sub_rev _ _).le.trans h

lemma Swap.unit (h : Swap A B t) (a : A ∈ unitary (Kernel N)) :
    Swap (star A) B t := by
  have e : star A * B - B * star A = star A * (B*A - A*B) * star A := by
    rw [mul_sub,sub_mul,← mul_assoc _ A B,a.1,one_mul,mul_assoc _ (B*A),
      mul_assoc B,a.2,mul_one]
  unfold Swap
  rw [e]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star,CStarRing.norm_of_mem_unitary a,mul_one]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star,CStarRing.norm_of_mem_unitary a,one_mul]
  exact h.flip

lemma Swap.sub (h : Swap A C t) (p : Swap B C u) : Swap (A-B) C (t+u) := by
  unfold Swap
  rw [sub_mul,mul_sub,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (add_le_add h p)

lemma Swap.sum (h : Swap A C t) (p : Swap B C u) : Swap (A+B) C (t+u) := by
  unfold Swap
  rw [add_mul,mul_add,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add h p)

lemma Swap.negate (h : Swap A B t) : Swap (1 - A) B t := by
  unfold Swap
  rw [sub_mul,mul_sub,one_mul,mul_one,sub_sub_sub_cancel_left]
  exact h.flip

lemma Swap.reflect (h : Swap A B t) : Swap (1+1 - A) B t := by
  unfold Swap
  rw [sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,sub_sub_sub_cancel_left]
  exact h.flip

lemma Swap.twin (h : Swap A B t) (a : A ∈ unitary (Kernel N)) :
    Swap (A - star A) B (2*t) ∧ Swap (1+1 - (A + star A)) B (2*t) := by
  rw [two_mul]
  exact ⟨h.sub (h.unit a),(h.sum (h.unit a)).reflect⟩

end LocalDet

#print axioms LocalDet.Swap.flip
#print axioms LocalDet.Swap.unit
#print axioms LocalDet.Swap.sub
#print axioms LocalDet.Swap.sum
#print axioms LocalDet.Swap.negate
#print axioms LocalDet.Swap.reflect
#print axioms LocalDet.Swap.twin

end FiveBox
end YMCS.Marked.FiniteLevel
