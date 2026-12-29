import BulkLocal
/-!
# Products and traces of real linear combinations of free walks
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

abbrev Family := ∀ M : Shape, Kernel M

inductive Degree (r : ℕ) : Family → Prop where
  | path (w : List Dir) (h : w.length ≤ r) : Degree r (fun M => walk M w)
  | plus {A B : Family} (a : Degree r A) (b : Degree r B) : Degree r (fun M => A M + B M)
  | minus {A B : Family} (a : Degree r A) (b : Degree r B) : Degree r (fun M => A M - B M)
  | scalar {A : Family} (c : ℝ) (a : Degree r A) : Degree r (fun M => c • A M)

variable {r s : ℕ} {A B : Family}

lemma Degree.left (b : Degree s B) (w : List Dir) (h : w.length ≤ r) :
    Degree (r+s) (fun M => walk M w * B M) := by
  induction b with
  | path v u =>
    simp_rw [← join_walk]
    exact .path _ (by rw [List.length_append]; omega)
  | plus _ _ a b =>
    simp_rw [Matrix.mul_add]
    exact a.plus b
  | minus _ _ a b =>
    simp_rw [Matrix.mul_sub]
    exact a.minus b
  | scalar c _ a =>
    simp_rw [Matrix.mul_smul]
    exact a.scalar c

lemma Degree.mul (a : Degree r A) (b : Degree s B) :
    Degree (r+s) (fun M => A M * B M) := by
  induction a with
  | path w h => exact b.left w h
  | plus _ _ a d =>
    simp_rw [Matrix.add_mul]
    exact a.plus d
  | minus _ _ a d =>
    simp_rw [Matrix.sub_mul]
    exact a.minus d
  | scalar c _ a =>
    simp_rw [Matrix.smul_mul]
    exact a.scalar c

lemma Degree.trace {M : Shape} (a : Degree r A) (h : spanOK N r) (k : spanOK M r) :
    average (A N) = average (A M) := by
  induction a with
  | path w t => exact same_walk _ (fun i => t.trans_lt (h i)) (fun i => t.trans_lt (k i))
  | plus _ _ x y =>
    simp only [average,trace_add,Complex.add_re,add_div] at *
    rw [x,y]
  | minus _ _ x y =>
    simp only [average,trace_sub,Complex.sub_re,sub_div] at *
    rw [x,y]
  | scalar c _ x =>
    simp only [average,trace_smul,Complex.smul_re,smul_eq_mul,mul_div_assoc] at *
    rw [x]

lemma constant (r : ℕ) : Degree r (fun M => (1:Kernel M)) :=
  Degree.path [] (Nat.zero_le _)

end BulkFree

end LocalDet

#print axioms LocalDet.BulkFree.Degree.left
#print axioms LocalDet.BulkFree.Degree.mul
#print axioms LocalDet.BulkFree.Degree.trace
#print axioms LocalDet.BulkFree.constant

end FiveBox
end YMCS.Marked.FiniteLevel
