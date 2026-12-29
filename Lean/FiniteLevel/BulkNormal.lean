import BulkDegree
/-!
# A short-walk expansion for every moment of the free normal remainder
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

open LatticePaths

namespace BulkFree

lemma grad_deg (i : Axis) : Degree 1 (fun M => dif M i) := by
  have p : Degree 1 (fun M => trans M i) := by
    have h := Degree.path [(i,false)] (r:=1) le_rfl
    simpa only [walk,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,hopDir,Bool.false_eq_true,if_false] using h
  exact (constant 1).minus p

lemma back_deg (i : Axis) : Degree 1 (fun M => star (dif M i)) := by
  have p : Degree 1 (fun M => star (trans M i)) := by
    have h := Degree.path [(i,true)] (r:=1) le_rfl
    simpa only [walk,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,hopDir,if_true] using h
  simp only [dif,star_sub,star_one]
  exact (constant 1).minus p

lemma cross_deg (i j : Axis) :
    Degree 4 (fun M => star (mixed M i j) * mixed M i j) := by
  simp only [mixed,star_mul]
  exact ((back_deg j).mul (back_deg i)).mul ((grad_deg i).mul (grad_deg j))

lemma twice_deg :
    Degree 4 (fun M => star (dirac (1:Field M) + dirac (1:Field M)) *
      (dirac (1:Field M) + dirac (1:Field M))) := by
  simp_rw [WilsonFree.square,← Nat.cast_smul_eq_nsmul ℝ]
  exact ((constant 4).scalar _).plus
    ((((cross_deg 0 1).plus (cross_deg 0 2)).plus (cross_deg 1 2)).scalar _)

lemma degree_four : Degree 4 remainder := by
  have t : remainder = fun M : Shape => 1 - (1/100:ℝ) •
      (star (dirac (1:Field M) + dirac (1:Field M)) *
       (dirac (1:Field M) + dirac (1:Field M))) := by
    funext M
    rw [remainder,free,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
      star_add,star_eq_conjTranspose,Matrix.add_mul,Matrix.mul_add]
    module
  rw [t]
  exact (constant 4).minus (twice_deg.scalar _)

lemma moment_degree (n : ℕ) : Degree (4*n) (fun M => remainder M ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact constant _
  | succ n ih =>
    simp_rw [pow_succ,Nat.mul_succ]
    exact ih.mul degree_four

end BulkFree

end LocalDet

#print axioms LocalDet.BulkFree.grad_deg
#print axioms LocalDet.BulkFree.back_deg
#print axioms LocalDet.BulkFree.cross_deg
#print axioms LocalDet.BulkFree.twice_deg
#print axioms LocalDet.BulkFree.degree_four
#print axioms LocalDet.BulkFree.moment_degree

end FiveBox
end YMCS.Marked.FiniteLevel
