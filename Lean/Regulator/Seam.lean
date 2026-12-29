import TimeCycle
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Analysis.Complex.Basic

/-!
# The sign of the cyclic change of variables

The signed time shift S obeys SᵀS = 1. Since 1-S is nonsingular,
det((1-Sᵀ) S) = det (-(1-S)) determines the sign without any
convention on ordering space, spin and time.
-/

namespace YMCS.Seam
open TimeCycle Matrix
noncomputable section

variable (I R : Type*) [Fintype I] [DecidableEq I] [CommRing R] (n : ℕ)

def move : Equiv.Perm (I × Fin (n+1)) := Equiv.prodCongr (Equiv.refl I) (finRotate (n+1))

theorem seam_entry (x y : I × Fin (n+1)) :
    shift I R n x y = if x = move I n y then (if y.2 = Fin.last n then -1 else 1) else 0 := by
  obtain ⟨i,t⟩ := x
  obtain ⟨j,s⟩ := y
  have f (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  cases s using Fin.lastCases with
  | last =>
    have ht : ¬ n + 1 = t.val := by omega
    by_cases h : t = 0 <;> by_cases e : i = j <;>
      simp [shift,lower,Matrix.mul_apply,start,readLast,move,Matrix.one_apply,
        ht,h,e,mul_ite]
  | cast s =>
    have he : s.val + 1 = t.val ↔ t = s.succ := by simp [Fin.ext_iff,eq_comm]
    simp [shift,lower,Matrix.mul_apply,start,readLast,move,Matrix.one_apply,f,he,
      Fin.castSucc_ne_last,ite_and]
    split_ifs <;> rfl

theorem inverse : (shift I R n)ᵀ * shift I R n = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.mul_apply,seam_entry]
    split <;> simp
  · simp [Matrix.mul_apply,seam_entry,Matrix.one_apply_ne h,mul_ite,Ne.symm h]

theorem ordinary :
    det (1 - shift I ℂ n) ≠ 0 := by
  have h := antiperiodic (n := n) (fun _ => (1 : Matrix I I ℂ))
  have e (t : Fin (n+1)) : partialProduct (fun _ => (1 : Matrix I I ℂ)) t = 1 := by
    induction t using Fin.induction with
    | zero => simp [partialProduct]
    | succ t ih => rw [first,ih,Matrix.one_mul]
  have d : blockDiagonal (fun _ : Fin (n+1) => (1 : Matrix I I ℂ)) = 1 := blockDiagonal_one
  rw [e,d,Matrix.one_mul] at h
  rw [h,← two_smul ℂ (1 : Matrix I I ℂ),det_smul,det_one]
  simp

theorem determinant :
    det (shift I ℂ n) = (-1:ℂ) ^ Fintype.card (I × Fin (n+1)) := by
  let S := shift I ℂ n
  have e : (1-S)ᵀ * S = -(1-S) := by
    rw [transpose_sub,transpose_one,Matrix.sub_mul,Matrix.one_mul,inverse,neg_sub]
  have f := congrArg Matrix.det e
  rw [det_mul,det_transpose,det_neg, mul_comm] at f
  exact mul_right_cancel₀ (ordinary I n) f

end
end YMCS.Seam
