import LoopMarkedPairSumStraight
/-!
# Either cyclic interval may be cleared before a Wilson pair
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


variable (e : Fin m → Fin n × Color × Color) (i j : Fin n)
    (A : Fin n → Fin n → ℝ) (D : Fin n → Block) (X Y : Block)
    (r t : Fin m) (z : ℂ)
variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
variable (p : Panel.Rule n) (U : Finset (Fin m)) (a : ℂ)
    (y : ℝ)
variable (S : Finset (Fin n))

lemma Arc.reverse (u : i ≠ j) (h : Arc p i j S) : Arc p j i S := by
  intro D hD a
  exact (pins_commute i j D _ _ p u).trans (h D hD a)

lemma Arc.extend {P : Finset (Fin n)} (h : Arc p i j S) (v : S ⊆ P) : Arc p i j P :=
  fun D g => h D fun k w => g k (v w)

theorem wrapped (u : i < j) : Arc (Panel.ordinary n) i j (Iic i ∪ Ici j) := by
  intro D h a
  have y : ∀ k ≥ j, D k = 1 :=
    fun k v => h k (mem_union_right _ (mem_Ici.mpr v))
  have z : ∀ k ≤ i, pinned j D (generator a) k = 1 := by
    intro k v
    rw [pinned_off _ _ _ _ (ne_of_lt (v.trans_lt u))]
    exact h k (mem_union_left _ (mem_Iic.mpr v))
  change trace (word _) / 2 = -(trace (word D) / 2)
  rw [move_left _ _ _ z,move_right _ _ _ y,trace_mul_comm,mul_assoc,square,
    mul_neg,mul_one,trace_neg,neg_div]

#print axioms Arc.reverse
#print axioms Arc.extend
#print axioms wrapped
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

