import LoopMarkedRadial

/-!
# Uniform-ball radial moments by two-sided contact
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


def poly (p : ℕ) (a : ℝ) := ∑ j ∈ range p, a^j

lemma poly_cont (p : ℕ) : Continuous (poly p) := by unfold poly; fun_prop

lemma poly_value (p : ℕ) : poly p 1 = p := by simp [poly]

lemma poly_times (p : ℕ) (a : ℝ) : (1-a)*poly p a = 1-a^p := by
  have q := geom_sum_mul a p
  unfold poly
  linarith

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
lemma shell_neg (r : ℝ) (p : ℕ) :
    radial μ r 0 (fun x => -(‖x‖^p)) = -shell μ r p := by
  rw [radial_zero,integral_neg]
  simp [shell,radial]

include dim hr

theorem solid (p : ℕ) :
    ((p:ℝ)+3) * shell μ r p = 3 * size μ r * r^p := by
  have e := contact
    (f:=fun a => poly (p+3) a * shell μ r p - poly 3 a * size μ r * r^p)
    (by unfold poly; fun_prop) (fun a ha => by
    have h := radial_height μ 0 (r:=r) (f:=fun x => -(‖x‖^p)) (by fun_prop)
      (-(r^p)) (fun _ hx => neg_le_neg (pow_le_pow_left₀ (norm_nonneg _) hx p))
      (fun _ hx => neg_le_neg (pow_le_pow_left₀ hr.le hx p)) (a*r)
    rw [shell_neg,shell_neg,shell_zero,shell_zero,
      shell_scaled μ dim ha,size_dilation μ dim ha] at h
    rw [mul_sub,← mul_assoc,poly_times,← mul_assoc,← mul_assoc,poly_times]
    linarith only [h])
  rw [poly_value,poly_value,Nat.cast_add,Nat.cast_ofNat] at e
  exact sub_eq_zero.mp e

#print axioms poly_times
#print axioms solid
end YMCS.Torus.WilsonLoop.Marked.Ball
