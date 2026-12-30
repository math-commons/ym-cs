import WSignalStrip
/-!
# Energy estimate for one occupied or empty longitudinal slice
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
variable {L : ℕ+} {a w J : ℕ} (j k : ZMod L.val)
  (u : 4*a < L.val) (p : 0 < w) (m : width w J ≤ a)

open YMCS.Marked.FiniteLevel.MixedUV.Axial
variable (r : ℕ)

lemma strip_count (L : ℕ+) (a : ℕ) :
    (univ.filter (fun x : ZMod L.val => strip a r x.val)).card ≤ 2*a := by
  rw [← card_range (2*a)]
  refine card_le_card_of_injOn (fun j => j.val-3*a*r) ?_ ?_
  · intro j hj
    obtain ⟨l,h⟩ := (mem_filter.mp hj).2
    exact mem_range.mpr (by dsimp only; omega)
  intro i hi j hj e
  obtain ⟨l,g⟩ := (mem_filter.mp hi).2
  obtain ⟨h,k⟩ := (mem_filter.mp hj).2
  apply ZMod.val_injective L.val
  dsimp only at e
  omega

include u p m in
lemma strip_cost (x : ZMod L.val) :
    (∑ j, ∑ k,
      ((diff (profile a w J r) (place L x j k) 1)^2 +
       (diff (profile a w J r) (place L x j k) 2)^2)) ≤
      if strip a r x.val then (50:ℝ)*J else 0 := by
  simp only [across_strip,through_strip]
  split
  · have g := transverse_work u p m
    simp only [transverse] at g
    simp only [sum_add_distrib]
    refine (add_le_add g ((sum_comm (s:=univ) (t:=univ)).le.trans g)).trans_eq ?_
    ring
  simp

#print axioms strip_count
#print axioms strip_cost
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
