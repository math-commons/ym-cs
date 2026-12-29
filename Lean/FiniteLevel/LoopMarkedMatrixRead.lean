import LoopMarkedFieldRead
/-!
# From a field-valued test to the controlled trace and entry probes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
namespace Chart
variable (C : Chart (fine l M) t b)
    (U : Model l M ε δ)

def Fits (C : Chart (fine l M) t b) (U : Model l M ε δ) : Prop :=
  ∀ X ∈ Gibbs.box (Free l M) (δ/ε), U.U X = C.value (displaced W ε X)

include src row W hb in
theorem continuous : ContinuousOn (fun X => C.value (displaced W ε X))
    (Gibbs.box (Free l M) (δ/ε)) := by
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  have c := observed_cont src row hb W (C.entry_read i j)
  exact (c.add (continuousOn_const (c:=(1:Block) i j))).congr
    (fun X _ => (sub_add_cancel _ _).symm)

include src row W hb in
theorem trace_fits (f : Fits W C U) : Model.ReadsTrace s L U C.centerSeries := by
  intro X hX
  rw [observed_increment src row hb W C.trace_read X hX,C.center_base,sub_zero,Model.trace,
    f X hX]
  rfl

lemma cell_fits (f : Fits W C U) (a c : Color)
    (X : Modes l M) (h : X ∈ Gibbs.box (Free l M) (δ/ε)) :
    probe W ε (C.entryValue a c) X = U.cell a c X := by
  rw [probe,C.base,sub_zero,Model.cell,Model.matrix,Matrix.sub_apply,f X h]
  rfl

include src row hb W in
theorem chosen {p : Map (Free l M)}
    (k : Covariant (δ/ε) (fun X => (C.value (displaced W ε X)).val))
    (d : HasRow ε (fun X => C.value (displaced W ε X)) p) :
    ∃ U : Model l M ε δ, U.p = p ∧ Fits W C U :=
  model_of_chart (radius_positive src) (C.continuous src row hb W) k d

#print axioms continuous
#print axioms trace_fits
#print axioms cell_fits
#print axioms chosen
end Chart
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
