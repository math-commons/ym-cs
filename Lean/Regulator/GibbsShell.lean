import GibbsMode
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}

def radial {E : Type} [NormedAddCommGroup E] (f : E → ℝ) (x : E) :=
  exp (f x - ‖x‖^2/2)

lemma half (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (f : E → ℝ) (s : ℝ) :
    (∫ x in closedBall (0:E) s, f ((2:ℝ)⁻¹ • x) ∂μ) =
      8 * ∫ x in closedBall (0:E) (s/2), f x ∂μ := by
  let F := (closedBall (0:E) (s/2)).indicator f
  have e : (closedBall (0:E) s).indicator (fun x => f ((2:ℝ)⁻¹ • x)) =
      fun x => F ((2:ℝ)⁻¹ • x) := by
    funext x
    have a : (2:ℝ)⁻¹ • x ∈ closedBall (0:E) (s/2) ↔ x ∈ closedBall (0:E) s := by
      rw [mem_closedBall,mem_closedBall,dist_zero_right,dist_zero_right,norm_smul,
        Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
      constructor <;> intro h <;> linarith
    unfold F
    by_cases h : x ∈ closedBall (0:E) s
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (a.mpr h)]
    rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt a.mp h)]
  rw [← integral_indicator measurableSet_closedBall,e,
    Measure.integral_comp_inv_smul_of_nonneg μ F (by norm_num : (0:ℝ) ≤ 2),dim]
  unfold F
  rw [integral_indicator measurableSet_closedBall,smul_eq_mul]
  norm_num

def Slow {E : Type} [NormedAddCommGroup E] (s : ℝ) (f : E → ℝ) : Prop :=
  ∀ x ∈ closedBall (0:E) s, ∀ y ∈ closedBall (0:E) s, |f x-f y| ≤ s/32*dist x y

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma shell_point {f : E → ℝ} (r : 0 < R) (b : Slow R f)
    {x : E} (hx : x ∈ closedBall (0:E) R) (l : R/2 ≤ ‖x‖) :
    radial f x ≤ 16/R^2 * radial f ((2:ℝ)⁻¹ • x) := by
  let y := (2:ℝ)⁻¹ • x
  have h : ‖x‖ ≤ R := by simpa using hx
  have v : ‖y‖ = ‖x‖/2 := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
    ring
  have hy : y ∈ closedBall (0:E) R := by
    rw [mem_closedBall,dist_zero_right,v]
    linarith
  have k := (le_abs_self _).trans (b _ hx _ hy)
  have a : dist x y ≤ R/2 := by
    rw [dist_eq_norm,show x-y = y by
      apply sub_eq_iff_eq_add.mpr
      unfold y
      rw [← add_smul,show (2:ℝ)⁻¹+2⁻¹ = 1 by norm_num,one_smul]]
    rw [v]; linarith only [h]
  have z : R^2/16 ≤ (f y - ‖y‖^2/2)-(f x - ‖x‖^2/2) := by
    rw [v]
    linarith only [k,pow_le_pow_left₀ (by positivity) l 2,
      mul_le_mul_of_nonneg_left a r.le,sq_nonneg R]
  have p := (z.trans (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at p
  unfold radial
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  change _ ≤ 16*exp (f y-‖y‖^2/2)
  linarith only [p]

end YMCS.Gibbs
end
