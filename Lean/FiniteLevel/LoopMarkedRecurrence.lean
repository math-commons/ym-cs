import LoopMarkedSolid

/-!
# All radial moments of a clipped Gaussian triple from finite-dimensional scaling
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


include hr dim

lemma upper_radial (p : ℕ) (ha : 0 < a) :
    a^(p+3) * radial μ r p (fun x => g (a • x)) ≤
      radial μ r p g + (a^(p+3)-1) * shell μ r p * exp (-(r^2)/2) := by
  have h := radial_height μ p (r:=r) (f:=g) (by unfold g; fun_prop) (exp (-(r^2)/2))
    (fun _ hx => exp_le_exp.mpr (by linarith [pow_le_pow_left₀ (norm_nonneg _) hx 2]))
    (fun _ hx => exp_le_exp.mpr (by linarith [pow_le_pow_left₀ hr.le hx 2])) (a*r)
  rw [radial_scaled μ dim ha,shell_scaled μ dim ha] at h
  linarith only [h]

omit hr dim in
lemma lower_radial (r : ℝ) (p : ℕ) (ha : 0 < a) :
    radial μ r p g + (1-a^2)/2 * radial μ r (p+2) g ≤
      radial μ r p (fun x => g (a • x)) := by
  unfold radial
  rw [← integral_const_mul,← integral_add
    (on_ball μ r _ (by unfold g; fun_prop)) (on_ball μ r _ (by unfold g; fun_prop))]
  refine integral_mono (on_ball μ r _ (by unfold g; fun_prop))
    (on_ball μ r _ (by unfold g; fun_prop)) ?_
  intro x
  have h := mul_le_mul_of_nonneg_left (tangent ha x) (by positivity : 0 ≤ ‖x‖^p)
  dsimp only
  rw [pow_add]
  linarith only [h]

theorem recurrence (p : ℕ) :
    radial μ r (p+2) g = (p+3:ℝ)*radial μ r p g - 3*r^p*boundary μ r := by
  have c := contact
    (f:=fun a => a^(p+3)*(1+a)*radial μ r (p+2) g -
      2 * poly (p+3) a * (radial μ r p g - shell μ r p * exp (-(r^2)/2)))
    (by unfold poly; fun_prop) (fun a ha => by
    have h := (mul_le_mul_of_nonneg_left (lower_radial μ r p ha)
      (pow_nonneg ha.le (p+3))).trans (upper_radial μ dim hr p ha)
    rw [mul_sub,show (1-a)*(2*poly (p+3) a*(radial μ r p g - shell μ r p * exp (-(r^2)/2))) =
      2 * ((1-a)*poly (p+3) a) * (radial μ r p g - shell μ r p * exp (-(r^2)/2)) by ring,
      poly_times]
    linarith only [h])
  rw [poly_value,Nat.cast_add,Nat.cast_ofNat,one_pow] at c
  have y := congrArg (fun x => x * exp (-(r^2)/2)) (solid μ dim hr p)
  unfold boundary
  linarith only [c,y]

theorem conditional_moment (p : ℕ) :
    (∫ x, ‖x‖^(p+2) ∂YMCS.Conditioned.law μ r) =
      (p+3:ℝ)*(∫ x, ‖x‖^p ∂YMCS.Conditioned.law μ r) - 3*r^p*(1-variance μ r) := by
  have u : 0 < YMCS.Conditioned.Z μ r := YMCS.Triple.positive μ hr
  rw [YMCS.Conditioned.eval,YMCS.Conditioned.eval,← radial,← radial,
    recurrence μ dim hr,variance]
  field_simp
  ring

#print axioms lower_radial
#print axioms upper_radial
#print axioms recurrence
#print axioms conditional_moment
end YMCS.Torus.WilsonLoop.Marked.Ball
