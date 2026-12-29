import LoopMarkedCoverHalo
/-!
# Unclaimed interactions and the deterministic cost of the stationary fillers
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


variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (i j : Fin n) (D : Fin n → Block) (y : ℝ)
    (p : Panel.Rule n)
variable {h : ℕ}
    (R : Fin h → MatrixAt n) (w : ∀ i j : Fin n, Choice p i j)
variable (x : Fin n) (u : Fin h) (k : Item n h)

def residue (A : MatrixAt n) :=
  ∑ i, ∑ j, if (w i j).claimed then 0 else |A i j|

lemma direct_eq :
    (∑ v : Cell n, raw g D p R w (.inr (u,v))) =
      coefficient d * residue p w (R u) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have h : (∑ j : Fin n, raw g D p R w (.inr (u,.inl j))) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [raw,if_pos (by trivial : settled p w (.inr (u,.inl i)))]
  rw [h,zero_add,residue,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  change (if (w i j).claimed then 0 else mass d (R u i j)) = _
  split <;> simp [packet_mass]

lemma all_raw :
    (∑ k, raw g D p R w k) =
      (∑ j, (filler g j D).cost) + coefficient d * (∑ u, residue p w (R u)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [raw,if_neg (by exact id : ¬ settled (h:=h) p w (.inl i))]
    rfl
  exact sum_congr rfl (fun u _ => direct_eq _ _ _ _ _ _)

#print axioms residue
#print axioms direct_eq
#print axioms all_raw
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

