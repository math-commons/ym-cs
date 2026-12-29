import LoopMarkedInkWhole
/-!
# Exact real-field evaluation of every deterministic matrix before costing the corrections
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
namespace Ink
variable {m n : ℕ}

open NormedSpace
variable (e : Fin m ≃ Fin n × Color × Color)
    (D : Fin n → Block) (F : Series (Fin m))

variable {N : Shape} {t b : ℝ} (C : Fin n → Chart N t b)
    {v : AngleSlot N → ℝ} (hb : b ≤ 1) (hv : ‖v‖ ≤ b)
    (T K : Series (Var N m))

def observed (Y : Field N) (i : Fin n) := ((C i).value Y).val

lemma unit_entries (Y : Field N) (i : Fin n) : ‖observed C Y i‖ ≤ 1 :=
  (unit_norm _).le

lemma freeze_plus {x : AngleSlot N → ℂ} (h : disk x) :
    frozen x (T+K) = frozen x T + frozen x K := by
  apply YMCS.Degrees.germ_ext
  filter_upwards with y hy
  have k := rc_unit hy
  have u : disk (Sum.elim x (rc y)) := by
    rintro (j|j); exact h j; exact k j
  change ev (rc y) _ = ev (rc y) _
  rw [freeze_ev _ h _ _ k,ev_eq _ k,map_add,← ev_eq _ k,← ev_eq _ k,
    freeze_ev _ h _ _ k,freeze_ev _ h _ _ k,ev_eq _ u,map_add]
  rfl

include hb hv in
lemma first_term :
    frozen (rc v) (bundle (C ∘ slot e) (left e) (right e) 0 0) =
      linearForm e (observed C (expPoint t v)) := by
  rw [bare_linear _ _ _ hb hv]
  rfl

include hb hv in
theorem convert :
    readout e 1 (seriesAt (bundle (C ∘ slot e) (left e) (right e) T K) (rc v)) =
      readout e (observed C (expPoint t v)) (seriesAt (T+K) (rc v)) := by
  have g := rc_unit (unit_box (hv.trans hb))
  have x : bundle (C ∘ slot e) (left e) (right e) T K =
      bundle (C ∘ slot e) (left e) (right e) 0 0 + (T + K) := by
    simp [bundle,live,add_assoc]
  rw [x,seriesAt,freeze_plus _ _ g,first_term _ _ hb hv,NormedSpace.exp_add,unpack,seriesAt]

include hb hv in
theorem init :
    readout e 1 (seriesAt (bundle (C ∘ slot e) (left e) (right e) 0 0) (rc v)) =
      ColourPath.loop C (expPoint t v) := by
  rw [seriesAt,first_term _ _ hb hv,exact_product]
  rfl

#print axioms unit_entries
#print axioms freeze_plus
#print axioms first_term
#print axioms convert
#print axioms init
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
