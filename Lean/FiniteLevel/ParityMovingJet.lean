import ParityMovingNorm
/-!
# Vanishing linear part makes the second coefficient independent of acceleration
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Degrees
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation SeriesGradient
variable {J : Type} (F : Series J) (v : J → ℝ)
variable [Fintype J] {x : ℝ → J → ℝ}

theorem moving_second (h : degreePart 1 F = 0) (e : x 0 = 0) (a : HasDerivAt x v 0) :
    Tendsto (fun t : ℝ => (evaluateReal F (x t) - evaluateReal F 0) / (t:ℂ)^2)
      (𝓝[≠] 0) (𝓝 (evaluateReal (degreePart 2 F) v)) := by
  let y (t : ℝ) := t⁻¹ • x t
  have z : Tendsto y (𝓝[≠] 0) (𝓝 v) := by
    simpa [e,y] using a.tendsto_slope_zero
  have u : Tendsto x (𝓝[≠] 0) (𝓝 0) := by
    rw [← e]
    exact a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have k : ∀ᶠ t in 𝓝[≠] (0:ℝ), ‖x t‖ ≤ 1 := u.norm.eventually (ge_mem_nhds (by simp))
  have tail : Tendsto (fun t : ℝ => evaluateReal (fromDegree 3 F) (x t)/(t:ℂ)^2)
      (𝓝[≠] 0) (𝓝 0) := by
    have d : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0:ℝ)).mono_left
        (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    refine squeeze_zero_norm' (a:=fun t => |t| * ‖y t‖^3 * ‖F‖) ?_
      (by simpa using (d.mul (z.norm.pow 3)).mul_const ‖F‖)
    filter_upwards [k,self_mem_nhdsWithin] with t b ht
    have n : t ≠ 0 := ht
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (by positivity)]
    refine (from_bound F (x t) 3 b).trans_eq ?_
    have r : ‖x t‖ = |t| * ‖y t‖ := by
      rw [← Real.norm_eq_abs,← norm_smul,show t • y t = x t from smul_inv_smul₀ n _]
    rw [r]
    ring
  have main := ((continuous_degree F 2).tendsto v).comp z
  have p := main.add tail
  rw [add_zero] at p
  refine p.congr' ?_
  filter_upwards [k,self_mem_nhdsWithin] with t b ht
  have n : t ≠ 0 := ht
  have c : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr n
  have l := at_degree F (y t) 2 t
  rw [show t • y t = x t from smul_inv_smul₀ n _] at l
  rw [quadratic_split F (x t) h b,l,Function.comp_apply]
  field_simp

#print axioms moving_second
end YMCS.Degrees
end
