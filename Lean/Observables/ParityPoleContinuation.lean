import ParityPoleMoving
import ParityPhaseRead
/-!
# Independence of the phase on the entire open product chart

The represented identities initially hold in nested neighborhoods.
Continue first in the high variables, then in the low ones.
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SeriesGradient ScoreRows ScoreRows.Propagation
open Propagation.Assembly Propagation.Assembly.Moving
variable {l : ℕ+} {M : Shape} {β τ : ℝ} {A : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {t z : ℝ} {k : ℤ}
    {V : SeriesMat l M} {S : YMCS.AnalyticHistory.Map (fine l M) M}
    {N : YMCS.AnalyticHistory.Family (fine l M)}
    {G G₁ G₂ G₃ : JointSource l M}
open Conversion YMCS.AnalyticHistory Angular
open YMCS.Torus.ParityClover.Bare
local notation "phaseOf" => YMCS.Torus.ParityClover.Bare.turn
variable {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

private lemma turn_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {f : E → AngleSlot M → ℝ} {g : E → Slot l M → ℝ}
    (a : ContDiffAt ℝ ω f p) (c : ContDiffAt ℝ ω g p)
    (h : ‖f p‖ < 1) (w : ‖g p‖ < 1) (b : ℝ) :
    ContDiffAt ℝ ω (fun y => phaseOf (response G b (f y) (g y))) p := by
  have n := (joint_norm _ _).trans_lt (max_lt h w)
  simp only [response,turn_exp]
  apply ContDiffAt.cexp
  apply ContDiffAt.mul _ contDiffAt_const
  apply ContDiffAt.mul contDiffAt_const
  refine Germ.cx (Germ.imag (ContDiffAt.sum fun i _ => contDiffAt_const.mul ?_))
  change ContDiffAt ℝ ω (evaluateReal (G i) ∘ (fun y => Sum.elim (g y) (f y))) p
  exact (YMCS.SeriesGradient.analytic_eval (G i) n).comp p (joint_at a c)

theorem MovingReal.turn_zero (a : MovingReal G) (b : ℝ) (hu : ‖u‖ < 1) (hx : ‖x‖ < 1) :
    phaseOf (response G b u x) = phaseOf (response G 0 u x) := by
  have high (d : ℝ) (u : AngleSlot M → ℝ) (q : ‖u‖ < 1) (x : Slot l M → ℝ)
      (r : ‖x‖ < 1) : ContDiffAt ℝ ω (fun y => phaseOf (response G d u y)) x := by
    exact turn_at (f:=fun _ => u) (g:=id) contDiffAt_const contDiffAt_id q r d
  have low (d : ℝ) (u : AngleSlot M → ℝ) (q : ‖u‖ < 1) :
      ContDiffAt ℝ ω (fun y => phaseOf (response G d y x)) u := by
    exact turn_at (f:=id) (g:=fun _ => x) contDiffAt_id contDiffAt_const q hx d
  refine continue_real one_pos (low b) (low 0) ?_ hu
  filter_upwards [a,Metric.ball_mem_nhds (0 : AngleSlot M → ℝ) zero_lt_one] with y e h
  have q : ‖y‖ < 1 := by simpa using h
  refine continue_real one_pos (high b y q) (high 0 y q) ?_ hx
  filter_upwards [e] with w m
  obtain ⟨r,p⟩ := m b
  rw [p,turn_mul,turn_exp]
  simp

theorem MovingReal.same_turn (a : MovingReal G) (b c : ℝ) (hu : ‖u‖ < 1) (hx : ‖x‖ < 1) :
    phaseOf (response G b u x) = phaseOf (response G c u x) :=
  (a.turn_zero b hu hx).trans (a.turn_zero c hu hx).symm

#print axioms MovingReal.turn_zero
#print axioms MovingReal.same_turn
end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
end
