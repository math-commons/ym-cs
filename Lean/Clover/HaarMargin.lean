import HaarBalance
/-!
# Recover price at exponential accuracy from a positive variation budget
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
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open Chosen Charts
variable {P : Plan l 1} {k i n d m : ℕ} {δ t J ρ s p w q : ℝ} {ht : 0 < t}
    {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {I : Laws M}
    {X : ℕ → Record}
open Extract
namespace HaarCost
variable {x : Record} {D θ c b E κ u : ℝ} {R : Shape3} {γ : Grid D θ k l.val}
variable {Q : Shape3 → Prop} {F G : Logs} {σ S z : ℝ} {Y : Shape3 → ℕ → Record}

variable {T : ℝ} {X₀ Z : ℂ}

lemma two : (2:ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]

lemma upper_log (hs : 80 ≤ S) (a : 0 < ‖X₀‖) (b : ‖Z‖ ≤ T)
    (e : ‖X₀-Z‖ ≤ T/exp (4*S)) : 0 < T ∧ log ‖X₀‖ ≤ log T + 1 := by
  have nn := (norm_nonneg _).trans b
  have z : ‖X₀‖ ≤ 2*T := by
    have w := e.trans (div_le_self nn (Real.one_le_exp_iff.mpr (by linarith)))
    linarith only [w,b,norm_le_norm_sub_add X₀ Z]
  have t : 0 < T := by linarith
  refine ⟨t,?_⟩
  rw [← Real.exp_le_exp,Real.exp_log a,Real.exp_add,Real.exp_log t,mul_comm]
  exact z.trans (mul_le_mul_of_nonneg_right two nn)

lemma to_center (hs : 80 ≤ S) (a : 0 < ‖X₀‖) (p : 0 < ‖Z‖)
    (z : 0 < T) (e : ‖X₀-Z‖ ≤ T/exp (4*S)) (b : log T ≤ log ‖Z‖ + S) :
    log ‖Z‖ ≤ log ‖X₀‖ + 1 := by
  have bound : T ≤ ‖Z‖ * exp S := by
    rwa [← Real.exp_le_exp,Real.exp_log z,Real.exp_add,Real.exp_log p] at b
  have small : T/exp (4*S) ≤ ‖Z‖ / 2 := by
    rw [div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<2)]
    apply (mul_le_mul bound two (by norm_num) (by positivity)).trans
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) p.le
  have size : ‖Z‖ ≤ 2*‖X₀‖ := by
    rw [norm_sub_rev] at e
    linarith only [e,small,norm_le_norm_sub_add Z X₀]
  rw [← Real.exp_le_exp,Real.exp_log p,Real.exp_add,Real.exp_log a,mul_comm]
  exact size.trans (mul_le_mul_of_nonneg_right two a.le)

theorem positive_price (hs : 80 ≤ S) (a : 0 < ‖X₀‖) (p : 0 < T)
    (e : ‖X₀-Z‖ ≤ T/exp (4*S)) (b : log T ≤ log ‖X₀‖ + (S+79)) :
    T ≤ exp (2*S)*‖Z‖ ∧ Z ≠ 0 := by
  have low : 2*(T/exp (2*S)) ≤ ‖X₀‖ := by
    rw [← mul_div_assoc,div_le_iff₀ (exp_pos _)]
    refine (mul_le_mul_of_nonneg_right two p.le).trans ?_
    rw [← Real.exp_log p,← Real.exp_log a,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith
  have y := e.trans (div_le_div_of_nonneg_left p.le (exp_pos _)
    (Real.exp_le_exp.mpr (show 2*S ≤ 4*S by linarith)))
  have f : T / exp (2*S) ≤ ‖Z‖ := by linarith only [low,y,norm_le_norm_sub_add X₀ Z]
  exact ⟨(div_le_iff₀' (exp_pos _)).mp f,norm_pos_iff.mp ((div_pos p (exp_pos _)).trans_le f)⟩

#print axioms upper_log
#print axioms to_center
#print axioms positive_price

end HaarCost

end YMCS.Level.PureGuard
