import LoopMarkedPanelFamily
/-!
# Exact products, repeated contours and additive anchor multiplicities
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
open Matrix
namespace Panel
open Ink
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (V : Family N n) (W : Family N m) (G : Field N → ℂ)
    {A B : ℝ} {u : Fin n → Axis} {v : Fin m → Axis}

def Family.combine : Family N (n+m) :=
  ⟨Fin.append V.x W.x, Fin.append V.dir W.dir, V.rule.combine W.rule⟩

theorem combine_fn (U : Field N) : (V.combine W).fn U = V.fn U * W.fn U := by
  have a : low ((V.combine W).matrix U) = V.matrix U := by
    funext i
    simp [low, Family.matrix,Family.combine]
  have b : high ((V.combine W).matrix U) = W.matrix U := by
    funext i
    simp [high, Family.matrix,Family.combine]
  change V.rule.fn _ * W.rule.fn _ = _
  rw [a,b]
  rfl

theorem combine_valid (p : V.valid) (q : W.valid) : (V.combine W).valid := by
  intro G adm
  have x : (V.combine W).mark G = W.mark (V.mark G) := by
    funext U
    rw [Family.mark,combine_fn,Family.mark,Family.mark,mul_assoc]
  rw [x]
  exact q _ (p _ adm)

theorem combine_count (p : Multiplicity V.origin u A) (q : Multiplicity W.origin v B) :
    Multiplicity (V.combine W).origin (Fin.append u v) (A+B) := by
  intro j x
  refine le_trans ?_ (add_le_add (p j x) (q j x))
  simp only [hitsAxis,natCast_card_filter]
  rw [Fin.sum_univ_add]
  simp only [Family.origin,Family.combine,Fin.append_left,Fin.append_right]
  apply add_le_add <;> apply sum_le_sum <;> intro i _ <;>
    split <;> exact le_rfl

#print axioms combine_fn
#print axioms combine_valid
#print axioms combine_count
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

