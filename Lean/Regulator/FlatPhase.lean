import SpinEntries
open Matrix Filter Finset
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Torus.WilsonFlat
noncomputable section
variable {N : Shape} {U : Field N} {ι : Type} [Fintype ι] [DecidableEq ι]

def order (N : Shape) : Index N ⊕ Index N ≃ State N where
  toFun := Sum.elim (inject 0) (inject 1)
  invFun a := if a.2.2 = 0 then .inl (a.1,a.2.1) else .inr (a.1,a.2.1)
  left_inv := by
    rintro (⟨x,c⟩|⟨x,c⟩) <;> simp [inject]
  right_inv := by
    rintro ⟨x,c,t⟩
    fin_cases t <;> simp [inject]

lemma group (U : Field N) :
    (dirac U + dirac U).submatrix (order N) (order N) =
      fromBlocks (A U) (B U) (C U) (D U) := by
  rw [← north,← south,← east,← west]
  ext (a|a) (b|b) <;> rfl

lemma double_positive {z : ℂ} {m : ℕ} (e : 0 < (2:ℂ)^m*z) : 0 < z := by
  have k : (2:ℂ)^m = ((2:ℝ)^m : ℝ) := by push_cast; rfl
  rw [k,Complex.pos_iff,Complex.re_ofReal_mul,Complex.im_ofReal_mul] at e
  exact Complex.pos_iff.mpr ⟨pos_of_mul_pos_right e.1 (by positivity),
    (mul_eq_zero.mp e.2.symm).resolve_left (by positivity) |>.symm⟩

/-- Flat holonomies and antiperiodic spin signs are allowed on all three axes. -/
theorem det_positive (h : energy U = 0) : 0 < (dirac U).det := by
  have p := determinant_blocks h
  rw [← group,det_submatrix_equiv_self,← two_smul ℂ,det_smul] at p
  exact double_positive p

theorem phase (h : energy U = 0) (k : ℤ) : 0 < determinant k U := by
  unfold determinant
  have p := det_positive h
  split
  · have s : star (dirac U).det = (dirac U).det := by
      apply Complex.ext <;> simp [← (Complex.pos_iff.mp p).2]
    rw [s]
    exact pow_pos p _
  · exact pow_pos p _
end
end YMCS.Torus.WilsonFlat
