import CornerZoom
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-!
# A single integrable majorant for all scales at each corner
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace YMCS.Terminal.Band.Scale
variable {t : ℝ}

lemma coord_bound {x : ℝ} (ht : 1 ≤ t) (h : |t⁻¹*x| ≤ π/2) :
    x^2 ≤ 4*t^2*sin (t⁻¹*x)^2 := by
  have p : 0 < t := by linarith
  have l : (1:ℝ)/2 ≤ 2/π := by
    rw [le_div_iff₀ pi_pos]
    linarith [pi_lt_four]
  have g := (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (mul_abs_le_abs_sin h)
  rw [abs_mul,abs_inv,abs_of_pos p] at g
  have e : |x| ≤ 2*t*|sin (t⁻¹*x)| := by
    field_simp at g
    simpa only [div_eq_inv_mul] using g
  have r := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs,mul_pow,sq_abs] at r
  linarith

lemma scaled_M (ht : 1 ≤ t) (x : Triple) (h : t⁻¹ • x ∈ central) (b : Corner) :
    1 + sq x ≤ 5 * M t (chart b (t⁻¹ • x)) := by
  have v (i : Fin 3) : (x i)^2 ≤ 4*t^2*sin (t⁻¹*x i)^2 :=
    coord_bound ht (abs_le.mpr ⟨h.1 i,h.2 i⟩)
  have j := lower (chart b (t⁻¹ • x)) ht
  rw [M_chart] at j ⊢
  simp only [B,sq,sine,Pi.smul_apply,smul_eq_mul] at j ⊢
  linarith [v 0,v 1,v 2,sq_nonneg (A b (t⁻¹ • x))]

lemma zoom_bound (b : Corner) {C : ℝ} (hc : 0 ≤ C)
    (d : ∀ q ∈ central, ‖jacobian b q‖ ≤ C) (ht : 1 ≤ t) (x : Triple) :
    ‖zoom b t x‖ ≤ C * 25 * profile x := by
  have v := sq_nn x
  rw [zoom,profile]
  by_cases h : t⁻¹ • x ∈ central
  · have l := zero_lt_one.trans_le (lower (chart b (t⁻¹ • x)) ht)
    rw [Set.indicator_of_mem h,cut,norm_div,Real.norm_of_nonneg (sq_nonneg _),
      ← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    have u := pow_le_pow_left₀ (by positivity) (scaled_M ht x h b) 2
    refine (mul_le_mul (d _ h) u (sq_nonneg _) hc).trans_eq ?_
    ring
  rw [Set.indicator_of_notMem h,norm_zero]
  positivity

theorem corner_limit (b : Corner) :
    Tendsto (fun t => ∫ q, density t (chart b q) ∂base) atTop (𝓝 (∫ x, localLimit b x)) := by
  obtain ⟨C,d⟩ := (show IsCompact central from isCompact_Icc).exists_bound_of_continuousOn
    (jac_cont b).continuousOn
  have hc := (norm_nonneg _).trans (d 0 (mem_of_mem_nhds central_mem))
  have z : Tendsto (fun t => ∫ x, zoom b t x) atTop (𝓝 (∫ x, localLimit b x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C*25*profile x)
      ?_ ?_ (profile_int.const_mul _) (ae_of_all _ (zoom_limit b))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (zoom_meas b ht).aestronglyMeasurable
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht using ae_of_all _ (zoom_bound b hc d ht)
  exact z.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => zoom_integral b ht)

#print axioms corner_limit

end YMCS.Terminal.Band.Scale
end
