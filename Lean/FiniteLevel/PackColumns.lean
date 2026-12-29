import LocalActivity
/-!
# A blank strip on either side acts by a Hilbert–Schmidt map on matrices
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Packing
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange Padding
open scoped Matrix.Norms.Frobenius
variable {N : Shape} {a b j r s l n m t u v : ℕ} {β : ℝ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}


def cols (A : S → Mat I) : Matrix (I × I) S ℂ := fun p i => A i p.1 p.2

def bothEnds (D E : Mat I) : Mat (I × I) :=
  fun x y => D x.1 y.1 * E y.2 x.2

omit [Fintype S] in
lemma action (D E : Mat I) (A : S → Mat I) :
    bothEnds D E * cols A = cols (fun i => D * A i * E) := by
  ext ⟨x,y⟩ i
  simp only [Matrix.mul_apply,cols,bothEnds,Fintype.sum_prod_type,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

omit [Fintype S] in
lemma pairing (A B : S → Mat I) (i j : S) :
    ((cols A)ᴴ * cols B) i j = LengthChange.gram (B j) (A i) := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,cols,conjTranspose_apply,
    LengthChange.gram,trace,diag_apply]
  rw [sum_comm]

lemma scalar (A B : Mat I) :
    LengthChange.gram A B = ∑ i, ∑ j, star (B i j) * A i j := by
  simp only [LengthChange.gram,trace,diag_apply,Matrix.mul_apply,conjTranspose_apply]
  rw [sum_comm]

lemma price (D E : Mat I) :
    LengthChange.gram (bothEnds D E) (bothEnds D E) = LengthChange.gram D D * LengthChange.gram E E := by
  simp only [scalar,bothEnds,Fintype.sum_prod_type,star_mul,Finset.sum_mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

lemma gram_real (A : Mat I) : LengthChange.gram A A = ((LengthChange.gram A A).re : ℂ) := by
  have a := LinkRP.adjoint_entry
    (A:=fun i k => LengthChange.gram (![A,A] i) (![A,A] k)) (gram_sum ![A,A]) 0 1
  change LengthChange.gram A A = conj (LengthChange.gram A A) at a
  apply Complex.ext
  · simp
  · have e := congrArg Complex.im a
    rw [Complex.conj_im] at e
    rw [Complex.ofReal_im]
    linarith

#print axioms action
#print axioms pairing
#print axioms price
#print axioms gram_real
end YMCS.Marked.FiniteLevel.Packing
