import LevelPeel
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

lemma break_power (a : 0 ≤ x) (h : 1 ≤ t) : x ^ t = x ^ (t-1) * x^((1:ℝ)) := by
  rw [← rpow_add_of_nonneg a (sub_nonneg.mpr h) zero_le_one,sub_add_cancel]

lemma HeatList.rest_upper (h : HeatList f X) (j : ℕ) (p : 1 ≤ t) :
    rest X j t ≤ X j^(t-1)*rest X j 1 := by
  have q := h.rest_sum j (zero_lt_one.trans_le p)
  have r := h.rest_sum j zero_lt_one
  rw [rest,rest,← tsum_mul_left]
  refine q.tsum_le_tsum ?_ (r.mul_left _)
  intro i
  rw [break_power (h.1 (i+j)) p]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow (h.1 _) (h.2.1 (Nat.le_add_left j i)) (sub_nonneg.mpr p))
    (rpow_nonneg (h.1 _) _)

lemma dominates (a : 0 ≤ y) (q : y < x) (B : ℝ) :
    ∀ᶠ t : ℝ in atTop, 1 < t ∧ y^(t-1)*B < x^t := by
  have v := a.trans_lt q
  have z := tendsto_rpow_atTop_of_base_lt_one (y/x)
    ((by norm_num : (-1:ℝ) < 0).trans_le (div_nonneg a v.le)) ((div_lt_one v).mpr q)
  have e : Tendsto (fun t : ℝ => t-1) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop (b+1)).mono fun _ r => by linarith
  have h : Tendsto (fun t : ℝ => (y/x)^(t-1)*B) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using
      (z.comp e).mul_const B
  filter_upwards [h.eventually (gt_mem_nhds v),eventually_gt_atTop (1:ℝ)] with t w e
  refine ⟨e,?_⟩
  rw [Real.div_rpow a v.le,div_mul_eq_mul_div,div_lt_iff₀ (rpow_pos_of_pos v _)] at w
  rw [break_power v.le e.le,rpow_one,mul_comm (x ^ (t-1))]
  exact w

end
end YMCS.Torus.ShortTrace
