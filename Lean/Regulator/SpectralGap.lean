import SpectralRows

/-!
A lower singular value bound applies to the dimensionless finite Dirac
matrix, divided by its chosen upper bound. No assumption is made on
the excitation spectrum of the physical transfer matrix.
-/

namespace YMCS.SpectralGap
open Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
  {δ : ℝ}

theorem rate (pos : 0 < δ) (sm : δ ≤ 1) :
    0 ≤ 1-δ/2 ∧ 1-δ/2 < 1 := by constructor <;> linarith

theorem quadratic (T : Matrix I I ℂ) (_nn : 0 ≤ δ) (sm : δ ≤ 1)
    (h : ∀ x : EuclideanSpace ℂ I, δ*‖x‖^2 + ‖toEuclideanCLM (𝕜 := ℂ) (n := I) T x‖^2 ≤
      2 * RCLike.re (inner ℂ x (toEuclideanCLM (𝕜 := ℂ) (n := I) T x))) :
    ‖(1 : Matrix I I ℂ) - T‖ ≤ 1-δ/2 := by
  have p : 0 ≤ 1-δ/2 := by linarith
  rw [← l2_opNorm_toEuclideanCLM,map_sub,map_one]
  refine opNorm_le_bound _ p fun x => ?_
  apply le_of_pow_le_pow_left₀ (two_ne_zero' ℕ) (mul_nonneg p (norm_nonneg x))
  rw [_root_.sub_apply,one_apply_eq_self,norm_sub_sq (𝕜 := ℂ)]
  linarith only [h x,sq_nonneg (δ*‖x‖)]

theorem dirac (T : Matrix I I ℂ) (nn : 0 ≤ δ) (sm : δ ≤ 1)
    (op : ‖T‖ ≤ 1) (low : ∀ x : EuclideanSpace ℂ I, δ*‖x‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) (n := I) T x‖) :
    ‖(1 : Matrix I I ℂ) - Tᴴ*T‖ ≤ 1-δ^2/2 := by
  apply quadratic _ (sq_nonneg δ) (by nlinarith)
  intro x
  rw [map_mul,← star_eq_conjTranspose,map_star,mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint,adjoint_inner_right,inner_self_eq_norm_sq]
  have h := (adjoint (toEuclideanCLM (𝕜 := ℂ) (n := I) T)).le_opNorm (toEuclideanCLM (𝕜 := ℂ) (n := I) T x)
  rw [adjoint.norm_map,l2_opNorm_toEuclideanCLM] at h
  have a := pow_le_pow_left₀ (norm_nonneg _) (h.trans
    (mul_le_of_le_one_left (norm_nonneg _) op)) 2
  have b := pow_le_pow_left₀ (mul_nonneg nn (norm_nonneg _)) (low x) 2
  rw [mul_pow] at b
  exact (add_le_add b a).trans_eq (two_mul _).symm

theorem hessian (T : Matrix I I ℂ) (nn : 0 ≤ δ) (sm : δ ≤ 1)
    (op : ‖T‖^2 ≤ δ)
    (low : ∀ x : EuclideanSpace ℂ I, δ*‖x‖^2 ≤ RCLike.re (inner ℂ x (toEuclideanCLM (𝕜 := ℂ) (n := I) T x))) :
    ‖(1 : Matrix I I ℂ) - T‖ ≤ 1-δ/2 := by
  apply quadratic T nn sm
  intro x
  have b := pow_le_pow_left₀ (norm_nonneg _) ((toEuclideanCLM (𝕜 := ℂ) (n := I) T).le_opNorm x) 2
  rw [mul_pow,l2_opNorm_toEuclideanCLM] at b
  rw [two_mul]
  exact add_le_add (low x) ((b.trans (mul_le_mul_of_nonneg_right op (sq_nonneg _))).trans (low x))

end
end YMCS.SpectralGap
