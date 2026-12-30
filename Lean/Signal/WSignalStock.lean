import WSignalClearing
/-!
# Separating all paid slots from the cross-pair series in the actual Gram polynomial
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

namespace PairSum
variable {m n h : ℕ} {d : ℕ+}
    (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (p : Panel.Rule n) (R : Fin h → MatrixAt n)
    (w : ∀ i j : Fin n, Choice p i j)

def paidItems (p : Panel.Rule n) (w : ∀ i j, Choice p i j) (h : ℕ) :=
  univ.filter (settled (h:=h) p w)

def unpaidItems (p : Panel.Rule n) (w : ∀ i j, Choice p i j) (h : ℕ) :=
  univ.filter (fun k => ¬ settled (h:=h) p w k)

def exchangeSeries :=
  ∑ k ∈ unpaidItems p w h, (stock g 1 p R w k).series

theorem exchange_sum :
    (∑ k ∈ paidItems p w h, (stock g 1 p R w k).series) + exchangeSeries g p R w =
    ∑ u, polynomial (Panel.labels g) (R u) := by
  rw [exchangeSeries,paidItems,unpaidItems,sum_filter_add_sum_filter_not,
    stock_sum,background]
  simp only [blank_single,sum_const_zero,zero_add]

variable (u₀ : Orthogonal p w g R)
include u₀

lemma exchange_sparse : Rod.TwoSlots (Panel.labels g) (exchangeSeries g p R w) :=
  Rod.thin_sum fun k hk => (u₀ k (mem_filter.mp hk).2).2

lemma exchange_vanish :
    Panel.decode p (Panel.factor d) (Panel.labels g) 1 (exchangeSeries g p R w) = 0 := by
  rw [exchangeSeries,map_sum]
  exact sum_eq_zero fun k hk => (u₀ k (mem_filter.mp hk).2).1.2

theorem paid_discount :
    Rod.discount (stock g 1 p R w) (paidItems p w h) = (Real.exp (rate p R w) : ℂ) := by
  rw [← positive_factor g 1 p R w,Rod.discount,Rod.discount,paidItems,sum_filter]
  congr 2
  apply sum_congr rfl
  intro i _
  split
  · rfl
  next b => exact (u₀ i b).1.1.symm

omit u₀ in
lemma exchange_bound {H : ℝ} (leak : crossSum p R w ≤ H) :
    ‖exchangeSeries g p R w‖ ≤ coefficient d * H := by
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun k _ =>
    (stock g 1 p R w k).bound) ?_)
  rw [unpaidItems,sum_filter]
  refine le_trans ?_ (raw_bound g p R w leak)
  apply sum_le_sum
  intro k _
  rw [raw]
  by_cases b : settled p w k <;> simp [b]

#print axioms exchangeSeries
#print axioms exchange_sum
#print axioms exchange_sparse
#print axioms exchange_vanish
#print axioms paid_discount
#print axioms exchange_bound
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
