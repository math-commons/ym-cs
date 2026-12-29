import LoopMarkedSensors
/-!
# A reversed sequence of exact chart travels, spectral rows and site locations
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
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable

open YMCS.Descent YMCS.Descent.First YMCS.Descent.Stokes
open YMCS.Torus.Vacuum.Slice.ScoreRows
open Assembly.Smoothing Assembly.Smoothing.MatrixData
open YMCS.SeriesGradient
open YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {l : ℕ+} {M N : Shape} {τ β t ξ Z μ₁ H₁ : ℝ} {k : ℤ}

open YMCS.Ward.Curvature
open ScoreRows.Propagation
variable {p : Setup l τ k} {q H : ℝ} {P : Shape} {d : ℕ}
    {T : Field M → Field N} {a : Site N → Site M}
    {F : Field P → Field M} {u : Site M → Site P}

structure Passage (p : Setup l τ k) (q H : ℝ) (T : Field M → Field N) : Prop where
  grow : N = fine l M
  gate : Continuation.Gate p.t
  stage : ∃ X, Travel p X (divided l M) q ∧
    (∀ o, RowAt p (samples p X) (divided l M o.base) o H) ∧
    ∀ U, InPatch p U → LocalLift.view p X U = T U

inductive Route (p : Setup l τ k) (q H : ℝ) :
    {M N : Shape} → (Field M → Field N) → (Site N → Site M) → ℕ → Prop where
  | stop {M : Shape} : Route p q H (id : Field M → Field M) id 0
  | grow {M N P : Shape} {d : ℕ} {T : Field M → Field N} {F : Field P → Field M}
      {u : Site M → Site P} (step : Passage p q H T) (tail : Route p q H F u d) :
    Route p q H (T ∘ F) (u ∘ divided l M) (d+1)

lemma Route.append (path : Route p q H T a d) (e : Passage p q H F) :
    Route p q H (T ∘ F) (divided l P ∘ a) (d+1) := by
  induction path with
  | stop => exact .grow e .stop
  | grow w _ ih => exact .grow w (ih e)

lemma Route.sizes (path : Route p q H T a d) : N = subGrid l M d := by
  induction path with
  | stop =>
    funext i
    apply Subtype.ext
    simp [fine,subGrid,dilation]
  | grow w _ ih =>
    rw [w.grow,ih]
    funext i
    apply Subtype.ext
    exact (lattice_step _ _ _ _).symm

lemma Route.places (path : Route p q H T a d) (x : Site N) (j : Axis) :
    (a x j).val = (x j).val / l.val^d := by
  induction path with
  | stop => simp
  | @grow M N P d T F u step _ ih =>
    have e := step.grow
    subst N
    change (u (parent l M x) j).val = _
    rw [ih,YMCS.AnalyticHistory.Powers.parent_val,Nat.div_div_eq_div_mul,pow_succ']

lemma Route.parent {T : Field M → Field (subGrid l M d)} {a : Site (subGrid l M d) → Site M}
    (path : Route p q H T a d) : a = Cells.parent (dilation l d) M := by
  funext x j
  apply ZMod.val_injective
  rw [path.places,YMCS.AnalyticHistory.Powers.parent_val]
  rfl

#print axioms Route.append
#print axioms Route.sizes
#print axioms Route.places
#print axioms Route.parent
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
