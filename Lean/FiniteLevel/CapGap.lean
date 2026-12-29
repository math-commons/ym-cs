import CapPairs
/-!
# A dimension-independent lower singular estimate from plaquette admissibility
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

lemma control_q (x : Vec N) (A : Kernel N) :
    -(‖A‖ * ‖x‖^2) ≤ WilsonFree.quadratic x A := by
  have h := (RCLike.abs_re_le_norm (inner ℂ x (act A x))).trans
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((act A).le_opNorm x) (norm_nonneg _)))
  rw [show ‖act A‖ = ‖A‖ from l2_opNorm_toEuclideanCLM A,
    mul_left_comm ‖x‖,← sq] at h
  exact (abs_le.mp h).1

lemma q_positive (x : Vec N) (U : Field N) (i j : Axis) :
    0 ≤ WilsonFree.quadratic x (positive U i j) := by
  rw [positive,adjoint_sq]
  exact sq_nonneg _

lemma q_pair (x : Vec N) (h : Cap ε U) (i j : Axis) (u : i ≠ j) :
    -(20*ε * ‖x‖^2) ≤ WilsonFree.quadratic x (bothWays U i j) := by
  have t := (neg_le_neg (mul_le_mul_of_nonneg_right (pair_cost h i j u)
    (sq_nonneg ‖x‖))).trans (control_q x _)
  have e : bothWays U i j = defectOp U i j + (positive U i j + positive U j i) :=
    (sub_add_cancel _ _).symm
  rw [e,add_q,add_q]
  exact le_add_of_le_of_nonneg t (add_nonneg (q_positive _ _ _ _) (q_positive _ _ _ _))

theorem cap_gap (h : Cap ε U) (x : Vec N) :
    (1-15*ε) * ‖x‖^2 ≤ ‖act (dirac U) x‖^2 := by
  have e := congrArg (WilsonFree.quadratic x) (total_square U)
  rw [adjoint_sq] at e
  have d (A : Kernel N) : act (A+A) x = (2 : ℕ) • act A x := by
    rw [two_smul,act,map_add,_root_.add_apply]
  rw [d,← Nat.cast_smul_eq_nsmul ℝ,norm_smul] at e
  simp only [show (4 : ℕ) = 2+2 from rfl,add_smul,two_smul,add_q,one_q] at e
  norm_num at e
  linarith only [e,q_pair x h 0 1 (by decide),q_pair x h 0 2 (by decide),
    q_pair x h 1 2 (by decide)]

end LocalDet

#print axioms LocalDet.control_q
#print axioms LocalDet.q_positive
#print axioms LocalDet.q_pair
#print axioms LocalDet.cap_gap

end FiveBox
end YMCS.Marked.FiniteLevel
