import FiniteReach

open Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.HighForm.Series

variable {I E Y : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace Y]

variable {P : I → Y} {L : ℝ} {A : Vec I E →ₗ[ℝ] Vec I E} {m K α : ℝ}
  (a : Reach P A L) (nL : 0 ≤ L)

variable [FiniteDimensional ℝ E] (h : A.IsSymmetric) (b : Bounds A m K)
  (p : 0 < m) (k : 0 < K) (s : m ≤ K) (e : 0 < α)
  (t : Real.exp (2*α*L) * rate m K < 1)
open Real

def constant (m K α L : ℝ) := (Real.sqrt K)⁻¹ * (1 - Real.exp (2*α*L) * rate m K)⁻¹

include k t in
lemma positive : 0 < constant m K α L :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr k)) (inv_pos.mpr (sub_pos.mpr t))

variable [DecidableEq I]

include a nL h b k s e in
lemma link_piece (i j : I) (x : E) (n : ℕ) :
    ‖(piece A K n (PiLp.single 2 j x)) i‖ ≤
      exp (-(2*α)*dist (P i) (P j)) * (Real.sqrt K)⁻¹ *
        (exp (2*α*L) * rate m K)^n * ‖x‖ := by
  have hn := low k s
  by_cases d : n * L < dist (P i) (P j)
  · rw [vanishes a nL i j x K n d,norm_zero]
    positivity
  have u := (PiLp.norm_apply_le (piece A K n (PiLp.single 2 j x)) i).trans
    (piece_bound h b k s _ n)
  rw [PiLp.norm_single] at u
  refine u.trans ?_
  rw [mul_pow,← exp_nat_mul]
  have v : 1 ≤ exp (-(2*α)*dist (P i) (P j)) * exp (n * (2*α*L)) := by
    rw [← exp_add]
    apply Real.one_le_exp
    nlinarith [mul_nonneg e.le (sub_nonneg.mpr (not_lt.mp d))]
  convert! mul_le_mul_of_nonneg_right v
    (by positivity : 0 ≤ (Real.sqrt K)⁻¹ * rate m K^n * ‖x‖) using 1 <;> ring

include a nL b p k s e t in
theorem link_exp (i j : I) (x : E) :
    ‖(root h (PiLp.single 2 j x)) i‖ ≤
      exp (-(2*α)*dist (P i) (P j)) * constant m K α L * ‖x‖ := by
  have v := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : I => E) i).hasSum
    (expansion h b p k (PiLp.single 2 j x))
  have lo := mul_nonneg (exp_pos (2*α*L)).le (low k s)
  have c := ((hasSum_geometric_of_lt_one lo t).mul_left
    (exp (-(2*α)*dist (P i) (P j)) * (Real.sqrt K)⁻¹)).mul_right ‖x‖
  refine (v.norm_le_of_bounded c (link_piece a nL h b k s e i j x)).trans_eq ?_
  unfold constant
  ring

include a nL b p k s e t in
omit [DecidableEq I] in
theorem sup_root (x : Vec I E) (i : I) {δ C : ℝ} (d : ∀ j, ‖x j‖ ≤ δ)
    (q : ∑ j, exp (-α*dist (P i) (P j)) ≤ C) :
    ‖(root h x) i‖ ≤ C * constant m K α L * δ := by
  have nd := (norm_nonneg _).trans (d i)
  have g := (positive k t).le
  let l := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : I => E) i).toLinearMap.comp (root h)
  change ‖l x‖ ≤ _
  rw [← split_vec x,map_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q g) nd)
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun j _ => (link_exp a nL h b p k s e t i j (x j)).trans ?_
  have u : exp (-(2*α)*dist (P i) (P j)) ≤ exp (-α*dist (P i) (P j)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  exact mul_le_mul (mul_le_mul_of_nonneg_right u g) (d j) (norm_nonneg _) (by positivity)

end YMCS.HighForm.Series
end
