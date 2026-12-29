import LoopMarkedTail

/-!
# Dilation and the boundary loss of the actual clipped triple law
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric Real
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Conditioned
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a)

def size (r : ℝ) := ∫ _x in closedBall (0:E) r, (1:ℝ) ∂μ

def boundary (r : ℝ) := size μ r * Real.exp (-(r^2)/2)

include dim ha in
lemma scaled (r : ℝ) (f : E → ℝ) :
    (∫ x in closedBall (0:E) (a*r), f x ∂μ) =
      a^3 * (∫ x in closedBall (0:E) r, f (a • x) ∂μ) := by
  let F := (closedBall (0:E) r).indicator (fun x => f (a • x))
  have eq : (closedBall (0:E) (a*r)).indicator f = fun x => F (a⁻¹ • x) := by
    funext x
    have m : a⁻¹ • x ∈ closedBall (0:E) r ↔ x ∈ closedBall (0:E) (a*r) := by
      rw [mem_closedBall,dist_zero_right,mem_closedBall,dist_zero_right,norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr ha).le,inv_mul_le_iff₀ ha]
    unfold F
    by_cases e : x ∈ closedBall (0:E) (a*r)
    · rw [Set.indicator_of_mem e,Set.indicator_of_mem (m.mpr e),smul_inv_smul₀ ha.ne']
    rw [Set.indicator_of_notMem e,Set.indicator_of_notMem (mt m.mp e)]
  rw [← integral_indicator measurableSet_closedBall,eq,
    Measure.integral_comp_inv_smul_of_nonneg μ F ha.le,dim]
  unfold F
  rw [integral_indicator measurableSet_closedBall,smul_eq_mul]

include dim ha in
lemma size_dilation (r : ℝ) : size μ (a*r) = a^3 * size μ r :=
  scaled μ dim ha r (fun _ => 1)

lemma on_ball (r : ℝ) (f : E → ℝ) (u : Continuous f) :
    IntegrableOn f (closedBall (0:E) r) μ := by
  letI := FiniteDimensional.proper ℝ E
  exact u.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

include hr
omit [BorelSpace E] in
lemma boundary_pos : 0 < boundary μ r := by
  have h : 0 < size μ r := by
    rw [size,setIntegral_const,smul_eq_mul,mul_one]
    exact ENNReal.toReal_pos (measure_closedBall_pos μ 0 hr).ne'
      (measure_closedBall_lt_top.ne)
  exact mul_pos h (exp_pos _)

#print axioms scaled
#print axioms size_dilation
#print axioms on_ball
#print axioms boundary_pos
end YMCS.Torus.WilsonLoop.Marked.Ball
