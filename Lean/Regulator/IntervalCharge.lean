import IntervalTest
open Filter Topology Finset
open scoped Classical
namespace YMCS.AnalyticHistory.Powers
noncomputable section
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution
open Ward Ward.Path Ward.Link Torus Torus.Cells
variable {H M V : Shape} {s D L F : ℝ} (h : 0 < s)
    {l : ℕ+} {b : ℕ} (B : Site V → Site H)


lemma constant_scale (s a : ℝ) {z : ℝ} (w : 1 ≤ z) :
    constant s (a*z) ≤ constant s a * z := by
  unfold constant
  rw [max_mul_of_nonneg _ _ (zero_le_one.trans w),
      max_mul_of_nonneg _ _ (zero_le_one.trans w)]
  exact max_le_max (by simpa using w)
    (max_le_max le_rfl (by apply le_of_eq; ring))

lemma charge_scale (s a : ℝ) {z : ℝ} (w : 1 ≤ z) :
    charge s (a*z) ≤ charge s a * z^4 := by
  rw [charge,charge,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [Path.price,Path.price,max_mul_of_nonneg _ _ (pow_nonneg (zero_le_one.trans w) _)]
  refine max_le_max ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w))
  have t : 0 ≤ constant s (a*z) := zero_le_one.trans (le_max_left _ _)
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t (constant_scale s a w) _) (by norm_num)

lemma shrink (s : ℝ) (r : Room l D) (n : ℕ) :
    charge s (input s D n) * rate l n ≤ charge s (faceStart s) * (D^4*Path.ratio l)^n := by
  rw [input,rate]
  refine (mul_le_mul_of_nonneg_right (charge_scale s (faceStart s) (one_le_pow₀ r.one))
    (pow_nonneg (ratio_pos l).le n)).trans_eq ?_
  rw [mul_assoc,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm]

lemma choose (s : ℝ) (r : Room l D) :
    ∃ n : ℕ, 0 < n ∧ charge s (input s D n) * rate l n ≤ 1/2 := by
  have c : D^4 * Path.ratio l < 1 := by
    rw [Path.ratio,← div_eq_mul_inv,div_lt_one (by positivity)]
    exact r.strict
  have w := tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg (pow_nonneg r.nn 4) (ratio_pos _).le) c
  have t : Tendsto (fun n : ℕ => charge s (faceStart s) * (D^4*Path.ratio l)^n)
      atTop (𝓝 0) := by simpa using w.const_mul (charge s (faceStart s))
  obtain ⟨n,p,a⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (t.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)))).exists
  exact ⟨n,p,(shrink s r n).trans a⟩
end
end YMCS.AnalyticHistory.Powers
