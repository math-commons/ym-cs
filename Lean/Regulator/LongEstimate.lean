import LongKernel

open Filter Finset Real
open scoped Topology Classical
noncomputable section
namespace YMCS.HighForm.Series

variable {I E Y : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace Y] {P : I → Y} {A : Vec I E →ₗ[ℝ] Vec I E}
    {m K γ B L α θ : ℝ}
    [FiniteDimensional ℝ E] [DecidableEq I]
    (h : A.IsSymmetric) (b : Bounds A m K) (p : 0 < m) (k : 0 < K) (s : m ≤ K)
    (w : Moment P (step A K) γ B) (g : 0 < γ) (d : 0 ≤ B)
    (r : SplitRate m K γ B L α θ)

include h b k s w g d r in
theorem split_piece (i j : I) (x : E) (n : ℕ) :
    ‖(piece A K n (PiLp.single 2 j x)) i‖ ≤
      exp (-(2*α)*dist (P i) (P j)) * (Real.sqrt K)⁻¹ * θ^n * ‖x‖ := by
  have hn := low k s
  by_cases z : dist (P i) (P j) ≤ n * L
  · have u := (PiLp.norm_apply_le (piece A K n (PiLp.single 2 j x)) i).trans
      (piece_bound h b k s _ n)
    rw [PiLp.norm_single] at u
    refine u.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg (exp_pos _).le hn) r.near n) (by positivity)) (norm_nonneg _)))
    rw [mul_pow,← exp_nat_mul]
    have v : 1 ≤ exp (-(2*α)*dist (P i) (P j)) * exp (n * (2*α*L)) := by
      rw [← exp_add]
      apply Real.one_le_exp
      nlinarith [mul_nonneg r.pos.le (sub_nonneg.mpr z)]
    convert! mul_le_mul_of_nonneg_right v
      (by positivity : 0 ≤ (Real.sqrt K)⁻¹ * rate m K^n * ‖x‖) using 1 <;> ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (exp_pos _).le d) r.far n) (by positivity)) (norm_nonneg _))
  rw [piece,LinearMap.smul_apply,PiLp.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (coeff n).1)]
  refine (mul_le_mul (mul_le_of_le_one_right (by positivity) (coeff n).2)
    (moment_power w g d i j x n) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_pow,← exp_nat_mul]
  have v : exp (-γ*dist (P i) (P j)) ≤
      exp (-(2*α)*dist (P i) (P j)) * exp (n*((2*α-γ)*L)) := by
    rw [← exp_add,exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.mpr r.le) (sub_nonneg.mpr (not_le.mp z).le)]
  convert! mul_le_mul_of_nonneg_right v
    (by positivity : 0 ≤ (Real.sqrt K)⁻¹ * B^n * ‖x‖) using 1 <;> ring

include b p k s w g d r in
theorem nonlocal_root (i j : I) (x : E) :
    ‖(root h (PiLp.single 2 j x)) i‖ ≤
      exp (-(2*α)*dist (P i) (P j)) * ((Real.sqrt K)⁻¹ * (1-θ)⁻¹) * ‖x‖ := by
  have v := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : I => E) i).hasSum
    (expansion h b p k (PiLp.single 2 j x))
  have c := ((hasSum_geometric_of_lt_one r.lo r.hi).mul_left
    (exp (-(2*α)*dist (P i) (P j)) * (Real.sqrt K)⁻¹)).mul_right ‖x‖
  refine (v.norm_le_of_bounded c (split_piece h b k s w g d r i j x)).trans_eq ?_
  ring

end YMCS.HighForm.Series
end
