import LoopMarkedEnergy

/-!
# Direct dilation and clipping identities for radial powers in dimension three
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


def radial (r : ℝ) (p : ℕ) (f : E → ℝ) :=
  ∫ x in closedBall (0:E) r, ‖x‖^p * f x ∂μ

def shell (r : ℝ) (p : ℕ) := radial μ r p (fun _ => 1)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
lemma radial_zero (f : E → ℝ) :
    radial μ r 0 f = ∫ x in closedBall (0:E) r, f x ∂μ := by simp [radial]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
lemma shell_zero : shell μ r 0 = size μ r := radial_zero _ _

include dim ha in
theorem radial_scaled (r : ℝ) (p : ℕ) (f : E → ℝ) :
    radial μ (a*r) p f = a^(p+3) * radial μ r p (fun x => f (a • x)) := by
  unfold radial
  rw [scaled μ dim ha]
  simp only [norm_smul,Real.norm_of_nonneg ha.le,mul_pow,mul_assoc]
  rw [integral_const_mul,pow_add]
  ring

include dim ha in
theorem shell_scaled (r : ℝ) (p : ℕ) :
    shell μ (a*r) p = a^(p+3) * shell μ r p :=
  radial_scaled μ dim ha r p (fun _ => 1)

theorem radial_sub (r : ℝ) (p : ℕ) {f : E → ℝ} (h : Continuous f) (c : ℝ) :
    radial μ r p f - shell μ r p * c = radial μ r p (fun x => f x - c) := by
  unfold shell radial
  simp only [mul_sub,mul_one]
  rw [← integral_mul_const,integral_sub (on_ball μ r _ (by fun_prop))
    (on_ball μ r _ (by fun_prop))]

theorem radial_height (p : ℕ) {f : E → ℝ} (h : Continuous f) (c : ℝ)
    (lo : ∀ x, ‖x‖ ≤ r → c ≤ f x)
    (hi : ∀ x, r ≤ ‖x‖ → f x ≤ c) (s : ℝ) :
    radial μ s p f - shell μ s p * c ≤ radial μ r p f - shell μ r p * c := by
  let u : E → ℝ := fun x => ‖x‖^p * (f x - c)
  have i (t : ℝ) := (on_ball μ t u (by unfold u; fun_prop)).integrable_indicator
    measurableSet_closedBall
  rw [radial_sub μ _ _ h,radial_sub μ _ _ h,radial,radial,
    ← integral_indicator measurableSet_closedBall,← integral_indicator measurableSet_closedBall]
  refine integral_mono (i s) (i r) (fun x => ?_)
  by_cases t : x ∈ closedBall (0:E) r
  · have v : 0 ≤ u x := mul_nonneg (by positivity) (sub_nonneg.mpr (lo x (by simpa using t)))
    rw [Set.indicator_of_mem t]
    by_cases w : x ∈ closedBall (0:E) s
    · rw [Set.indicator_of_mem w]
    rwa [Set.indicator_of_notMem w]
  have z : r ≤ ‖x‖ := le_of_not_ge (fun w => t (by simpa using w))
  have v : u x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hi x z))
  rw [Set.indicator_of_notMem t]
  by_cases w : x ∈ closedBall (0:E) s
  · rwa [Set.indicator_of_mem w]
  rw [Set.indicator_of_notMem w]

#print axioms radial_scaled
#print axioms shell_scaled
#print axioms radial_sub
#print axioms radial_height
end YMCS.Torus.WilsonLoop.Marked.Ball
