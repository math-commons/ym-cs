import ProbePowers
/-!
# The exponential series with the exact iterated difference
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData

namespace Probe
variable {X : Type*} [Group X] {H : X → Prop} {A B : Set (X → ℝ)}
  {b d : ℝ} {i j n : ℕ}

lemma series (a : ℝ) : HasSum (fun n : ℕ => a^n / n.factorial) (exp a) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

lemma delta_series (L : List X) (f : X → ℝ) (a : ℝ) (x : X) :
    HasSum (fun n : ℕ => a^n / n.factorial * delta L (fun y => f y^n) x)
      (delta L (fun y => exp (a * f y)) x) := by
  induction L generalizing x with
  | nil =>
    convert series (a*f x) using 1
    ext n
    simp only [delta, mul_pow]
    ring
    rfl
  | cons g L ih =>
    simpa only [delta, jump, mul_sub] using (ih x).sub (ih (x*g))

lemma power_cost (ha : 0 ≤ a) (hb : 0 ≤ b) (D n : ℕ) :
    ((n:ℝ)*b)^D ≤ exp (1/(a+2))^n * (D.factorial * ((a+2)*b)^D) := by
  have z : 0 < a+2 := by positivity
  have e := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ (n:ℝ)*(1/(a+2))) D
  rw [div_le_iff₀ (by positivity), Real.exp_nat_mul] at e
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ ((a+2)*b)^D))
  rw [← mul_pow, mul_assoc, ← mul_assoc (1/(a+2)), one_div, inv_mul_cancel₀ z.ne', one_mul]

lemma exp_price (ha : 0 ≤ a) : a * exp (1/(a+2)) ≤ a+2 := by
  have e := Five.exp_estimate (by positivity : 0 ≤ 1/(a+2))
    ((div_le_div_of_nonneg_left zero_le_one (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ a+2)))
  refine (mul_le_mul_of_nonneg_left e ha).trans ?_
  field_simp
  linarith

theorem Stable.exponential (h : Stable H A b) (L : List X) (hL : ∀ g ∈ L, H g)
    {f : X → ℝ} (hf : f ∈ A) (ha : 0 ≤ a) (x : X) :
    |delta L (fun y => exp (a*f y)) x| ≤
      exp (a+2) * (L.length.factorial * ((a+2)*b)^L.length) := by
  have hb := h.pos
  have u := (series (a*exp (1/(a+2)))).mul_right
    ((L.length.factorial:ℝ) * ((a+2)*b)^L.length)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (exp_price ha))
    (by positivity : 0 ≤ (L.length.factorial:ℝ) * ((a+2)*b)^L.length))
  rw [← Real.norm_eq_abs]
  apply (delta_series L f a x).norm_le_of_bounded u
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a^n / (n.factorial:ℝ))]
  refine (mul_le_mul_of_nonneg_left
    ((h.power L hL hf n x).trans (power_cost ha hb _ _)) (by positivity)).trans ?_
  rw [mul_pow a]
  exact le_of_eq (by ring)

#print axioms Stable.exponential

end Probe

end YMCS.Level.PureGuard
