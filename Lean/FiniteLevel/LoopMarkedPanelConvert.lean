import LoopMarkedPanelCount
/-!
# Contraction with all ordered background factors on the real patch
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


variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val) (p : Rule n)
    (D : Fin n → Block) (F : Series (Fin m))
open NormedSpace
variable {t b : ℝ} (C : Fin n → Chart N t b) {v : AngleSlot N → ℝ}
    (hb : b ≤ 1) (hv : ‖v‖ ≤ b) (T K : Series (Var N m))
variable {l : ℕ+} {σ ρ : ℝ} {hσ : 0 ≤ σ} {q : Fin m → Site N}
    {G G₁ : Field N → ℂ}

include hb hv in
lemma first_read :
    frozen (rc v) (bundle (sheets g C) (Ink.left (labels g)) (Ink.right (labels g)) 0 0) =
      background g (Ink.observed C (expPoint t v)) := by
  rw [bare_linear _ _ _ hb hv]
  rfl

include hb hv in
theorem convert_all :
    ruleAt g p 1 (seriesAt (bundle (sheets g C) (Ink.left (labels g)) (Ink.right (labels g)) T K) (rc v)) =
      ruleAt g p (Ink.observed C (expPoint t v)) (seriesAt (T+K) (rc v)) := by
  have u := rc_unit (unit_box (hv.trans hb))
  have x : bundle (sheets g C) (Ink.left (labels g)) (Ink.right (labels g)) T K =
      bundle (sheets g C) (Ink.left (labels g)) (Ink.right (labels g)) 0 0 + (T + K) := by
    simp [bundle,live,add_assoc]
  rw [x,seriesAt,freeze_plus _ _ u,first_read _ _ hb hv,NormedSpace.exp_add,unpack_all,seriesAt]

include hb hv in
theorem init_all :
    ruleAt g p 1 (seriesAt (bundle (sheets g C) (Ink.left (labels g)) (Ink.right (labels g)) 0 0) (rc v)) =
      p.fn (Ink.observed C (expPoint t v)) := by
  rw [seriesAt,first_read _ _ hb hv,evaluate_all]

#print axioms first_read
#print axioms convert_all
#print axioms init_all
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

