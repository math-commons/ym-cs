import WSignalBeside
/-!
# Exact opposite side values against every active trial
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
variable {L : ℕ+} {a w J p : ℕ} (u : 4*a < L.val) (pos : 0 < w)
  (m : width w J ≤ a) (room : 3*a*p < L.val)
open YMCS.Marked.FiniteLevel.MixedUV.Axial LatticePaths

variable {y : Fourier.Point L} {r : Fin p} (h : Cabin (L:=L) a w r.val y)
    (s : Fin p) (i : ℕ) (hi : i < a)

include h room hi in
lemma lower_strip : strip a r.val (advance y 0 i 0).val := by
  have t := fits (a:=a) r
  obtain ⟨l,z⟩ := h.fst
  rw [beside_val _ _ _ (by change _ < L.val; omega)]
  exact ⟨by omega,by omega⟩

include h room hi pos in
lemma lower_signal :
    profile (L:=L) a w J s.val (advance y 0 i) = if r = s then (J:ℝ) else 0 := by
  have g := lower_strip room h i hi
  rw [profile,transverse_same _ _ (by decide : (1:Axis) ≠ 0),
    transverse_same _ _ (by decide : (2:Axis) ≠ 0)]
  by_cases t : r = s
  · subst s
    rw [if_pos g, if_pos rfl]
    exact crest (L:=L) _ _ pos _ h.snd.1 h.snd.2.le h.trd.1 h.trd.2.le
  rw [if_neg t, if_neg (fun u => t (Fin.ext (exclusive _ g u)))]

include h u m in
lemma upper_signal :
    profile (L:=L) a w J s.val (advance (advance y 1 a) 0 i) = 0 := by
  have wh := (widen w J).trans m
  obtain ⟨l,z⟩ := h.snd
  rw [profile,transverse_same _ _ (by decide : (1:Axis) ≠ 0)]
  split
  · apply trough (L:=L) _ _ m
    change 2*a ≤ (advance y 1 a 1).val
    rw [beside_val y 1 a (by change _ < L.val; omega)]
    omega
  rfl

#print axioms lower_strip
#print axioms lower_signal
#print axioms upper_signal
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
