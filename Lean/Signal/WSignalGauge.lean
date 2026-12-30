import WSignalFrame
/-!
# A moving gauge leaves the full Schur pairing invariant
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
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

namespace Signal
open YMCS.Curvature.Block
open ScoreRows Propagation.Assembly
variable {M : Shape} {x : Fields M} {U : ℝ → Field M}
    (h : atIdentity U (vel (asSpace x)))

variable (a : Site M → Axis → ℝ)

def shift (a : Site M → Axis → ℝ) (x : Fields M) : Fields M :=
  fun c y i => a y c + x c y i - a (Torus.step y i) c

lemma shift_same {C : Schur.Cov M} {β : ℝ} (p : Schur.Positive C) :
    Same (metric β C) (shift a x) x := by
  apply metric_same p
  intro i
  funext y j k
  simp only [YMCS.TreeQuotient.curl,YMCS.Curvature.Block.angle,shift,Torus.step,
    Prediction.d,Complex.ofReal_add,Complex.ofReal_sub,add_right_comm y (Pi.single j 1) (Pi.single k 1)]
  ring

lemma lie_combine (u v w : Axis → ℝ) :
    Vacuum.algebra (fun i => u i + v i - w i) =
    Vacuum.algebra u + Vacuum.algebra v + -Vacuum.algebra w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Vacuum.algebra] <;> ring

include h in
lemma rotate_velocity {g : ℝ → Frames M}
    (p : ∀ y, Jet (fun s => (g s y).val) (Vacuum.algebra (a y))) :
    atIdentity (fun s => rotate (g s) (U s)) (vel (asSpace (shift a x))) := by
  intro e
  change Jet _ (Vacuum.algebra
    (fun i => a e.1 i + asSpace x e i - a (Torus.step e.1 e.2) i))
  rw [lie_combine]
  exact Prediction.prod (Prediction.prod (p _) (h e))
    (Prediction.inverse (g:=fun s => g s (Torus.step e.1 e.2)) (p _))

#print axioms shift_same
#print axioms rotate_velocity
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
