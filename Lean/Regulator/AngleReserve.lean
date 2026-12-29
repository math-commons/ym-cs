import UnchangedCore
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
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}


def Covers (t q d : ℝ) : Prop :=
  0 < d ∧ d < 1 ∧
    ∀ {N : Shape} {u : AngleSlot N → ℝ}, ‖u‖ < d → Small q (expPoint t u)

theorem covers (p : 0 < q) (j : Gate t) : ∃ d, Covers t q d := by
  obtain ⟨r,h,k⟩ := to_link p
  have e := j.pos
  refine ⟨min (1/2) (r/t),lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num),?_⟩
  intro N u hu
  obtain ⟨m₀,n₀⟩ := lt_min_iff.mp hu
  have c : ‖u‖ ≤ 1 := by linarith
  rw [← j.reads (unit_box c)]
  apply k
  apply (field_box h).mpr
  intro a b
  change |t * enter t u (a,b)| < _
  rw [abs_mul,abs_of_pos e,← Real.norm_eq_abs,mul_comm]
  exact (lt_div_iff₀ e).mp ((norm_le_pi_norm _ _).trans_lt ((j.inside c).trans_lt n₀))

lemma exp_at (t : ℝ) (u : AngleSlot M → ℝ) : FieldAt (expPoint t) u :=
  Colour.angle_field (chart_at contDiffAt_id)

lemma exp_zero (t : ℝ) : expPoint (M := M) t 0 = 1 := by
  rw [expPoint,atField,map_zero,smul_zero,Colour.links_zero]

lemma exp_tends (M : Shape) (t : ℝ) : Tendsto (expPoint (M := M) t) (𝓝 0) (𝓝 1) := by
  simpa only [exp_zero] using (limit_fields (exp_at (M := M) t 0)).tendsto

theorem exp_compact (M : Shape) (t d : ℝ) :
    IsCompact ((expPoint (M := M) t) '' Metric.closedBall 0 d) :=
  (isCompact_closedBall _ _).image (continuous_iff_continuousAt.mpr
    (fun u => limit_fields (exp_at t u)))

end
end YMCS.Torus.Vacuum.Slice.Continuation
