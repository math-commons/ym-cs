import WilsonSlice
import Seam

/-!
# The temporal hopping matrix with the original link rotations
-/

namespace YMCS.GaugeTime
open WilsonSlice TimeCycle Matrix
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
  (B C V : Fin (n+1) → Mat I)

def dirac : Spin (I × Fin (n+1)) :=
  let S := shift I ℂ n
  fromBlocks (blockDiagonal B - S * (blockDiagonal V)ᴴ) (blockDiagonal C)
    (-(blockDiagonal C)ᴴ) (blockDiagonal B - blockDiagonal V * Sᵀ)

def groupSpin (A : Mat ((I ⊕ I) × Fin (n+1))) : Spin (I × Fin (n+1)) :=
  let e := (Equiv.sumProdDistrib I I (Fin (n+1))).symm
  A.submatrix e e

omit [Fintype I] [DecidableEq I] in
theorem group_diagonal (D : Fin (n+1) → Mat I) :
    groupSpin (blockDiagonal fun t => fromBlocks (B t) (C t) (V t) (D t)) =
      fromBlocks (blockDiagonal B) (blockDiagonal C) (blockDiagonal V) (blockDiagonal D) := by
  ext (⟨i,t⟩|⟨i,t⟩) (⟨j,s⟩|⟨j,s⟩) <;> simp [groupSpin,blockDiagonal_apply]

theorem group_shift (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :
    groupSpin (shift (I ⊕ I) ℂ n) =
      fromBlocks (shift I ℂ n) 0 0 (shift I ℂ n) := by
  ext (⟨i,t⟩|⟨i,t⟩) (⟨j,s⟩|⟨j,s⟩) <;> simp [groupSpin,Seam.seam_entry,Seam.move]

omit [DecidableEq I] [Fintype I] in
theorem adjoint :
    blockDiagonal (fun t => (V t)ᴴ) = (blockDiagonal V)ᴴ := by
  ext ⟨i,t⟩ ⟨j,s⟩
  by_cases e : t = s
  · subst s
    simp
  · simp [blockDiagonal_apply,e,Ne.symm e]

omit [DecidableEq I] in
theorem mul_spin (A D : Mat ((I ⊕ I) × Fin (n+1))) :
    groupSpin (A * D) = groupSpin A * groupSpin D := by
  unfold groupSpin
  rw [submatrix_mul_equiv]

omit [Fintype I] [DecidableEq I] in
theorem negative : blockDiagonal (fun t => -(V t)) = -(blockDiagonal V) :=
  blockDiagonal_neg V

omit [Fintype I] [DecidableEq I] in
theorem subtract (A D : Mat ((I ⊕ I) × Fin (n+1))) :
    groupSpin (A - D) = groupSpin A - groupSpin D := rfl

omit [Fintype I] [DecidableEq I] in
theorem sub_blocks (P Q R S P' Q' R' S' : Mat I) :
    fromBlocks P Q R S - fromBlocks P' Q' R' S' =
      fromBlocks (P-P') (Q-Q') (R-R') (S-S') := by
  ext (_|_) (_|_) <;> rfl

omit [Fintype I] in
theorem diagonal_id (I : Type*) [DecidableEq I] (n : ℕ) :
    blockDiagonal (fun _ : Fin (n+1) => (1 : Mat I)) = 1 := blockDiagonal_one

theorem diagonal_zero (I : Type*) (n : ℕ) :
    blockDiagonal (fun _ : Fin (n+1) => (0 : Mat I)) = 0 := blockDiagonal_zero

def change : Spin (I × Fin (n+1)) := fromBlocks (blockDiagonal V) 0 0 (shift I ℂ n)

def raw :=
  blockDiagonal (fun t => pivot (B t) (C t) (V t)) -
    blockDiagonal (fun t => incoming (B t) (C t)) * shift (I ⊕ I) ℂ n

theorem reorder (h : ∀ t, (V t)ᴴ * V t = 1) :
    dirac B C V * change V = groupSpin (raw B C V) := by
  have hg : (blockDiagonal V)ᴴ * blockDiagonal V = 1 := by
    rw [← adjoint,← blockDiagonal_mul,funext h,diagonal_id]
  rw [raw,subtract,mul_spin,group_shift]
  simp only [pivot,incoming]
  rw [group_diagonal,group_diagonal,diagonal_id,diagonal_zero,
    negative,negative,negative,blockDiagonal_mul,blockDiagonal_mul,negative,adjoint]
  rw [dirac,change]
  rw [fromBlocks_multiply,fromBlocks_multiply,sub_blocks]
  simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,Matrix.one_mul]
  rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc _ _ (blockDiagonal V),
    Matrix.mul_assoc _ _ (shift I ℂ n),hg,Seam.inverse]
  simp [sub_eq_add_neg,add_comm]

theorem raw_det (he : Even (Fintype.card I)) (d : ∀ t, (V t).det = 1)
    (h : ∀ t, (V t)ᴴ * V t = 1) :
    (dirac B C V).det = (raw B C V).det := by
  have sign : Even (Fintype.card (I × Fin (n+1))) := by
    rw [Fintype.card_prod]
    exact he.mul_right _
  have e := congrArg Matrix.det (reorder B C V h)
  have hdet : det (change V) = 1 := by
    rw [change,det_fromBlocks_zero₁₂,det_blockDiagonal,Seam.determinant,sign.neg_one_pow]
    simp [d]
  rw [det_mul,hdet,mul_one,groupSpin,det_submatrix_equiv_self] at e
  exact e

end
end YMCS.GaugeTime
