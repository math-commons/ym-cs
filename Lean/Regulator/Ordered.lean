import TimeCycle
import Fock
import Mathlib.Order.Interval.Finset.Fin

/-!
# Ordered traces and the determinant of a time cycle
-/

namespace YMCS.Ordered
open TimeCycle Matrix Finset
noncomputable section
variable {n : ℕ} {I R : Type*} [CommRing R] [Fintype I]
    (A : Fin (n+1) → Matrix I I R) (w : Fin (n+1) → R)

def dress (k : ℕ) (t : Fin (n+1)) := w t • Fock.lift k (A t)

theorem ordered (k : ℕ) (t : Fin (n+1)) :
    partialProduct (dress A w k) t =
      (∏ s ∈ Finset.Iic t, w s) • Fock.lift k (partialProduct A t) := by
  induction t using Fin.induction with
  | zero =>
    have e : Finset.Iic (0 : Fin (n+1)) = {0} := by ext; simp
    simp [e,partialProduct,dress]
  | succ t ih =>
    have e : Finset.Iic t.succ = insert t.succ (Finset.Iic t.castSucc) := by
      ext s
      simp only [mem_Iic,mem_insert,Fin.le_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc]
      omega
    have ne : t.succ ∉ Finset.Iic t.castSucc := by simp [Fin.le_def]
    rw [first,first,ih,e,prod_insert ne,Fock.multiply,dress,smul_mul_assoc,
      mul_smul_comm,smul_smul]

def thermal (I R : Type*) [CommRing R] [Fintype I] (n : ℕ)
    (T : (k : ℕ) → Fin (n+1) → Matrix (Sector.State I k) (Sector.State I k) R) :=
  ∑ k : Fin (Fintype.card I + 1), trace (partialProduct (T k.val) (Fin.last n))

variable [DecidableEq I]

theorem full :
    thermal I R n (dress A w) =
      (∏ t, w t) * det (1 - blockDiagonal A * shift I R n) := by
  have e : Finset.Iic (Fin.last n) = Finset.univ := by ext; simp [Fin.le_def]; omega
  unfold thermal
  simp_rw [ordered,e,Matrix.trace_smul,smul_eq_mul]
  rw [← Finset.mul_sum,Fock.sum_trace,antiperiodic]

theorem raw (P Y : Fin (n+1) → Matrix I I R) (h : ∀ t, P t * A t = Y t) :
    det (blockDiagonal P - blockDiagonal Y * shift I R n) =
      thermal I R n (dress A (fun t => (P t).det)) := by
  rw [full]
  have f : blockDiagonal P * blockDiagonal A = blockDiagonal Y := by
    rw [← blockDiagonal_mul,funext h]
  rw [← f,Matrix.mul_assoc,← mul_one_sub,det_mul,det_blockDiagonal]

end
end YMCS.Ordered
