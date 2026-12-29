import StripBessel
set_option autoImplicit false
open Matrix Real Finset
open scoped ComplexOrder ComplexConjugate Classical
namespace YMCS.StripPrice
noncomputable section
namespace Cut
variable {I : Type} [Fintype I] [DecidableEq I]

variable (M : Mat I) (e : I → ℝ)
def scale := diag (fun j => (√(e j))⁻¹)

omit [Fintype I] in
lemma scale_adj : (scale e)ᴴ = scale e := by
  simp [scale,diag]

lemma scaled (h : Mᴴ * M = diag e) :
    (M * scale e)ᴴ * (M * scale e) =
      diag (fun j => if e j = 0 then 0 else 1) := by
  rw [conjTranspose_mul,scale_adj,← Matrix.mul_assoc,Matrix.mul_assoc _ Mᴴ,h]
  simp only [scale,diag,diagonal_mul_diagonal]
  congr 1
  funext i
  have g := congrArg (fun A : Mat I => A i i) h
  simp only [col_sq,diag,diagonal_apply_eq,Complex.ofReal_inj] at g
  have nn : 0 ≤ e i := g ▸ sum_nonneg fun _ _ => sq_nonneg _
  split_ifs with v
  · simp [v]
  have a := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne nn (Ne.symm v))
  have b : (√(e i))⁻¹ * e i * (√(e i))⁻¹ = 1 := by
    field_simp
    rw [Real.sq_sqrt nn]
  exact_mod_cast b

lemma scale_iso (h : Mᴴ * M = diag e) :
    M * scale e * ((M * scale e)ᴴ * (M * scale e)) = M * scale e := by
  rw [scaled M e h]
  ext i j : 2
  simp only [diag,mul_diagonal,scale]
  split_ifs with a <;> simp_all

lemma restore (h : Mᴴ * M = diag e) (i j : I) :
    (M * scale e) i j * (√(e j) : ℝ) = M i j := by
  have g := congrArg (fun A : Mat I => A j j) h
  simp only [col_sq,diag,diagonal_apply_eq,Complex.ofReal_inj] at g
  have b := single_le_sum (f := fun i => ‖M i j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [g] at b
  simp only [scale,diag,mul_diagonal,Complex.ofReal_inv]
  by_cases a : 0 < e j
  · rw [mul_assoc,inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.2 a).ne'),mul_one]
  have z : M i j = 0 := norm_eq_zero.mp (by nlinarith)
  simp [z]

end Cut
end
end YMCS.StripPrice
