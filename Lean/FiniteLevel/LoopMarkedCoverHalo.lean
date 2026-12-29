import LoopMarkedCoverPrefix
/-!
# The weighted chronological hull load is a scalar sum of Gram entries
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

def halo (A : MatrixAt n) := ∑ i, ∑ j, if x ∈ (w i j).hull then |A i j| else 0

lemma halo_eq :
    ∑ v, barrierAt (stage g p R w u) x v =
      coefficient d * (|R u x x| + halo p w x (R u)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,mul_add]
  congr 1
  · change (∑ i, if x ∈ ({i} : Finset (Fin n)) then mass d (R u i i) else 0) = _
    simp [packet_mass]
  rw [halo,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  change (if x ∈ (w i j).hull then mass d (R u i j) else 0) = _
  split <;> simp [packet_mass]

theorem total_eq :
    totalLoad (stock g D p R w) level x =
      (filler g x D).cost +
      ∑ u : Fin h, (u.val+2:ℝ) * (coefficient d * (|R u x x| + halo p w x (R u))) := by
  rw [totalLoad,Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · simp only [level,Nat.cast_zero,zero_add,one_mul]
    change (∑ j, if x ∈ ({j} : Finset (Fin n)) then (filler g j D).cost else 0) = _
    simp
  apply sum_congr rfl
  intro u _
  rw [← halo_eq g p R w x u,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [level,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
  rfl

#print axioms halo
#print axioms halo_eq
#print axioms total_eq
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

