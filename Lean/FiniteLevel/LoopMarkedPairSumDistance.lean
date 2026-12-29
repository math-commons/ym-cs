import LoopMarkedPairSumPrice
/-!
# Reading the full outgoing distance weight at a two-slot key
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
namespace PairSum
open Ink (slot)
open Rod (Piece lives footprint)
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable {l : ℕ+} {ε δ : ℝ} (e : Fin m → Fin n × Color × Color)
    (U : Fin n → Model l M ε δ) (A B : Fin n → Fin n → ℝ)
variable (q : Fin m → Site (fine l M)) (a c : Fin m → Color)
    (L : Fin m → Model l M ε δ) (Y : Series (Var M m))
    {σ : ℝ} (hσ : 0 ≤ σ) {b r : ℝ}
    (h : ∀ i, cost (leaves hσ q i) (touch (Slot.labels M i) Y) ≤ b)
    (k : Calculated q a c L Y hσ r) (i : Fin m)

lemma double_support (j : Fin m) : (double M i j).support = ({.inr i,.inr j} : Finset _) := by
  ext k
  simp only [Finsupp.mem_support_iff,double,degree,Finsupp.add_apply,Finsupp.single_apply,
    mem_insert,mem_singleton]
  split_ifs <;> simp_all
  grind

lemma target_at : target q (Sum.inr i) = scaledSite l (q i) := rfl

lemma distance_weight (j : Fin m) :
    (leaves hσ q i).val (Slot.key M i (some j)) =
      Real.exp (σ * dist (scaledSite l (q i)) (scaledSite l (q j))) := by
  have h : (leaves hσ q i).val (Slot.key M i (some j)) =
      (w (target q) hσ {scaledSite l (q i)}).val (double M i j) := by
    simp [leaves,outgoing,Marked.anchor,SpatialCost.actual,SpatialCost.positions,w,target,Slot.key]
  rw [h]
  simp [w,double_support,Set.image_insert_eq,target_at,Metric.diam_pair]

lemma casimir_zero : casimir 0 0 0 0 = -1 := by
  norm_num [casimir,generator,Ball.unit,Colour.lie,Vacuum.algebra,Fin.sum_univ_three,
    show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide,
    show (0:Axis) ≠ 2 by decide,show (1:Axis) ≠ 2 by decide,Complex.I_mul_I]

#print axioms double_support
#print axioms target_at
#print axioms distance_weight
#print axioms casimir_zero
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

