import CenterRayAngle
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}


theorem center_first (c : ScoreRows.Chart B hr σ b t X)
    (s : ContDiffAt ℝ ω (selected B) 0) (p : 0 < σ*b) (w : 0 < t)
    {a : ℝ} (j : 0 < a) (h : a ≤ σ*b*t) (k : 4*a ≤ σ*b*t^2)
    {v : Space M} (f : ‖v‖ ≤ a) (e : Edge l M) (i : Axis) :
    |fill (continued X (σ*b) t v) e i - fill (Slice.response B v) e i| ≤ a/8 := by
  have y : 0 < σ*b*t := mul_pos p w
  have z : |a/(σ*b*t)| ≤ 1 := by rw [abs_of_pos (by positivity),div_le_one y]; exact h
  have d (i) : |divide a v i| ≤ 1 := by
    rw [divide,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr j),inv_mul_le_iff₀ j,mul_one]
    exact (norm_le_pi_norm (v i.1) i.2).trans ((norm_le_pi_norm v i.1).trans f)
  have g : (a/(σ*b*t)) • divide a v = divide (σ*b*t) v := by
    unfold divide
    rw [smul_smul,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ j.ne',one_mul]
  rw [fill,fill]
  split
  · simp; positivity
  rename_i he
  have b₁ := chart_error c s p d z (⟨e,he⟩,i)
  rw [g,divide_read y] at b₁
  refine b₁.trans ?_
  rw [div_pow,mul_pow (σ*b),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have t₀ := mul_le_mul_of_nonneg_left k (mul_pos j p).le
  nlinarith only [t₀]

end
end YMCS.Torus.Vacuum.Slice.Continuation
