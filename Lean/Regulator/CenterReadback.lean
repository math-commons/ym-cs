import AngleReserve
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
variable (gate : Gate t) (cover : Covers t q d) (core : AtCore B P Q E q m H r D)
  (hu : ‖u‖ < d) (rep : ReadsCenter B t Y)


def angleInput (t : ℝ) (u : AngleSlot M → ℝ) := atField t (enter t u)

include gate cover hu

lemma angle_field : lift (angleInput t u) = expPoint t u :=
  gate.reads (unit_box (hu.trans cover.2.1).le)

lemma angle_coord : Vacuum.coord (expPoint t u) = angleInput t u := by
  rw [← angle_field gate cover hu,inverse_coords]

lemma angle_input_at : ContDiffAt ℝ ω (angleInput t) u :=
  chart_at (gate.regular (hu.trans cover.2.1))

include core in
theorem actual_at : FieldAt (fun v => E.center (expPoint t v)) u := by
  have s := core.analytic (angleInput t u) (by rw [angle_field gate cover hu]; exact cover.2.2 hu)
  intro e i j
  refine ((s e i j).comp u (angle_input_at gate cover hu)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hu)] with v hv
  simp only [Function.comp_apply,angle_field gate cover hv]

include core rep in
theorem center_readback : E.center (expPoint t u) = readCenter Y t u := by
  funext e
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  let f := fun v => (E.center (expPoint t v) e).val i j
  let g := fun v => (readCenter Y t v e).val i j
  refine continue_real (u := f) (v := g) cover.1
    (fun _ h => actual_at gate cover core h e i j) ?_ ?_ hu
  · intro v h
    have m₀ := h.trans cover.2.1
    have a := (gate.inside m₀.le).trans_lt m₀
    have w := vector_at ((realRead_at Y a).comp v (gate.regular m₀))
    exact (raw_regular _ e i j).comp v w
  filter_upwards [(exp_tends M t).eventually core.germ,center_agrees rep,
    (enter_limit M t).eventually Propagation.boxes,Propagation.boxes] with v m₁ b c a
  simp only [f,g,m₁,b c,gate.reads a]

end
end YMCS.Torus.Vacuum.Slice.Continuation
