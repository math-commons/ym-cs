import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin

/-!
# Antiperiodic time cycle

The open chain has determinant one. The closing term is a product
through the final slice. The proof includes one and two time steps.
-/

namespace YMCS.TimeCycle
open Matrix
noncomputable section

variable {n : ℕ} {I R : Type*} [CommRing R] (A : Fin (n+1) → Matrix I I R)

def lower : Matrix (I × Fin (n+1)) (I × Fin (n+1)) R :=
  Matrix.of fun x y => if y.2.val + 1 = x.2.val then A x.2 x.1 y.1 else 0

def start : Matrix (I × Fin (n+1)) I R :=
  Matrix.of fun x j => if x.2 = 0 then A 0 x.1 j else 0

variable [DecidableEq I] [Fintype I]

def readLast (I R : Type*) [DecidableEq I] [CommRing R] (n : ℕ) :
    Matrix I (I × Fin (n+1)) R :=
  Matrix.of fun i y => if y = (i,Fin.last n) then 1 else 0

def partialProduct (t : Fin (n+1)) : Matrix I I R :=
  Fin.induction (A 0) (fun s B => A s.succ * B) t

def column : Matrix (I × Fin (n+1)) I R :=
  Matrix.of fun x j => partialProduct A x.2 x.1 j

theorem det_open : det (1-lower A) = 1 := by
  let b : I × Fin (n+1) → (Fin (n+1))ᵒᵈ := fun a => OrderDual.toDual a.2
  have h : BlockTriangular (1-lower A) b := by
    rintro ⟨i,t⟩ ⟨j,s⟩ ht
    change t.val < s.val at ht
    have hne : (i,t) ≠ (j,s) := fun e => (ne_of_lt ht) (congrArg (fun x => x.2.val) e)
    simp [lower,Matrix.one_apply_ne hne,show s.val + 1 ≠ t.val by omega]
  rw [h.det_fintype]
  refine Finset.prod_eq_one fun t _ => ?_
  have hs : (1-lower A).toSquareBlock b t = 1 := by
    ext x y
    have eq : x.val.2.val = y.val.2.val :=
      congrArg (fun z => (OrderDual.ofDual z).val) (x.property.trans y.property.symm)
    change (1-lower A) x.val y.val = _
    simp [lower,Matrix.one_apply,Subtype.val_inj,show y.val.2.val + 1 ≠ x.val.2.val by omega]
  rw [hs,det_one]

omit [DecidableEq I] in
theorem solve (i j : I) (t : Fin (n+1)) :
    (column A - lower A * column A) (i,t) j = start A (i,t) j := by
  cases t using Fin.cases with
  | zero =>
    simp [Matrix.mul_apply,lower,column,partialProduct,start]
  | succ t =>
    have hh (s : Fin (n+1)) : s.val = t.val ↔ s = t.castSucc := by
      simp [Fin.ext_iff]
    simp [Matrix.mul_apply,Fintype.sum_prod_type,lower,column,start,hh,ite_mul,
      partialProduct,Fin.induction_succ]

theorem solve_open : (1 - lower A) * column A = start A := by
  rw [Matrix.sub_mul,Matrix.one_mul]
  ext ⟨i,t⟩ j
  exact solve A i j t

omit [DecidableEq I] in
theorem first (t : Fin n) : partialProduct A t.succ = A t.succ * partialProduct A t.castSucc := by
  simp [partialProduct]

theorem close : readLast I R n * column A = partialProduct A (Fin.last n) := by
  ext i j
  simp [Matrix.mul_apply,readLast,column,ite_mul]

theorem cyclic :
    det (1 - lower A + start A * readLast I R n) = det (1 + partialProduct A (Fin.last n)) := by
  rw [← solve_open A,Matrix.mul_assoc,← mul_one_add,det_mul,
    det_open,one_mul,det_one_add_mul_comm,close]

def shift (I R : Type*) [CommRing R] [DecidableEq I] [Fintype I] (n : ℕ) :
    Matrix (I × Fin (n+1)) (I × Fin (n+1)) R :=
  lower (fun _ => (1 : Matrix I I R)) -
    start (n := n) (fun _ => (1 : Matrix I I R)) * readLast I R n

theorem lower_mul : blockDiagonal A * lower (fun _ => 1) = lower A := by
  ext ⟨i,t⟩ ⟨j,s⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,blockDiagonal_apply,ite_mul,zero_mul]
  simp [lower,Matrix.one_apply,mul_ite]

theorem start_mul : blockDiagonal A * start (fun _ => 1) = start A := by
  ext ⟨i,t⟩ j
  by_cases h : t = 0
  · subst t
    simp [Matrix.mul_apply,Fintype.sum_prod_type,start,blockDiagonal_apply,
      Matrix.one_apply,mul_ite]
  · simp [Matrix.mul_apply,Fintype.sum_prod_type,start,blockDiagonal_apply,
      Matrix.one_apply,mul_ite,h]

theorem antiperiodic :
    det (1 - blockDiagonal A * shift I R n) = det (1 + partialProduct A (Fin.last n)) := by
  rw [shift,Matrix.mul_sub,lower_mul,← Matrix.mul_assoc,start_mul,sub_sub_eq_add_sub,
    add_sub_right_comm,cyclic]

end
end YMCS.TimeCycle
