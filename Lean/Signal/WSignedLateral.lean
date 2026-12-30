import WSignalSquare
/-! Inter-trace charge at large in-plane separation. -/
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

open ScoreRows.Propagation.Assembly
namespace Signal
open PairSum
open YMCS.Torus.WilsonLoop.Marked.Ball.Selection
variable {l : ℕ+} {m H : ℝ} (s : Scale l m H) (δ w b σ : ℝ) (d : ℕ+)
    {β x α z A B C ε : ℝ} {a n N j h : ℕ}

lemma retreat {L u v : ℕ} [NeZero L] (x y : ZMod L) (e : u ≤ a) (f : v ≤ a)
    (g : 2*a ≤ L) :
    (y-x).valMinAbs.natAbs ≤ (y+(v:ZMod L)-(x+(u:ZMod L))).valMinAbs.natAbs+a := by
  have t : ((u:ZMod L)-(v:ZMod L)).valMinAbs.natAbs ≤ a := by
    simpa only [zero_add] using
      ((small_axis a g f e 0).trans_le (show width1 v u ≤ a by unfold width1; omega))
  have z := (ZMod.natAbs_valMinAbs_add_le (y+(v:ZMod L)-(x+(u:ZMod L))) ((u:ZMod L)-(v:ZMod L))).trans
    (Int.natAbs_add_le _ _)
  rw [show y+(v:ZMod L)-(x+(u:ZMod L))+((u:ZMod L)-(v:ZMod L)) = y-x by abel] at z
  exact z.trans (Nat.add_le_add_left t _)

variable {F : Shape} (x y : Site F) {r : ℕ}

lemma lateral (g : 2*a ≤ (F 0).val)
    (e : r+a ≤ (y 0-x 0).valMinAbs.natAbs) (p : 0 < σ) (l : ℕ+) (n : ℕ) :
    Lag (Panel.single (squareLoop x 0 1 a)) (Panel.single (squareLoop y 0 1 a)) l n σ r := by
  intro α b c
  refine ⟨b,fun i j => c.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ p.le) (by positivity))⟩
  change _ ≤ gap (ColourPath.bases (squareLoop x 0 1 a) i)
    (ColourPath.bases (squareLoop y 0 1 a) j)
  rw [square_edge,square_edge]
  refine le_trans ?_ (gap_axis _ _ 0)
  rw [at_first _ _ _ (by decide),at_first _ _ _ (by decide)]
  exact_mod_cast Nat.le_of_add_le_add_right (e.trans (retreat (x 0) (y 0)
    (turn_small a i.val).1 (turn_small a j.val).1 g))

lemma normal (e : r ≤ (y 2-x 2).valMinAbs.natAbs) (p : 0 < σ) (l : ℕ+) (n a : ℕ) :
    Lag (Panel.single (squareLoop x 0 1 a)) (Panel.single (squareLoop y 0 1 a)) l n σ r := by
  intro α b c
  exact square_across x y 0 1 2 a (by decide) (by decide) p b
    (c.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast e) p.le) (by positivity)))

#print axioms lateral
#print axioms normal

end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
