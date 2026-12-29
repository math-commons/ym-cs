import OrderSubstitute

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation SeriesGradient
variable {J : Type}

variable {d : ℕ} {F : Series J} (v : J → ℝ) (h : ∀ i, |v i| ≤ 1)

lemma zero_origin (a : Starts (d+1) F) : evaluateReal F 0 = 0 :=
  (Ward.Scalar.at_zero F).trans (a _ (by simp [degree_count]))

include h in
lemma ray_error (a : Starts (d+1) F) :
    Tendsto (fun t : ℝ => evaluateReal F (t • v) / (t:ℂ)^d) (𝓝[≠] 0) (𝓝 0) := by
  have p : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine squeeze_zero_norm' (a := fun x : ℝ => |x| * ‖F‖) ?_ (by simpa using p.abs.mul_const ‖F‖)
  filter_upwards [p.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1)),self_mem_nhdsWithin]
    with x hx hx0
  have e : x ≠ 0 := hx0
  have t : |x| ≤ 1 := hx.le
  have k := ray_bound v h F (d+1) t
  rw [starts_iff.mp a] at k
  rw [eval_eq _ _ (inside v h t),← on_ray,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    div_le_iff₀ (by positivity)]
  exact k.trans_eq (by ring)

include h in
lemma homogeneous_ray (a : degreePart d F = F) {s : ℝ} (e : |s| ≤ 1) :
    evaluateReal F (s • v) = (s:ℂ)^d * evaluateReal F v := by
  have w := part_ray v F d s
  rwa [a,on_ray v _ s (inside v h e),unit v h,← eval_eq,← eval_eq] at w

lemma fixed_part {s : ℝ} (p : 0 < s) (u : s ≤ 1) (a : degreePart 2 F = F) :
    ClassicalTail.energyAt s F = F := by
  apply same
  intro m
  have b := congrArg (entry m) a
  rw [degreePart,select_entry] at b
  rw [ClassicalTail.energyAt,AbsoluteSeries.scale,dilate,twist_entry (fun n => fit_power n p.le u),
    Complex.real_smul,← mul_assoc,← Complex.ofReal_mul]
  split at b
  next e => rw [e,inv_mul_cancel₀ (by positivity),Complex.ofReal_one,one_mul]
  rw [← b,mul_zero]

end
end YMCS.Degrees
