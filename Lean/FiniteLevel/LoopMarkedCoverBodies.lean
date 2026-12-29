import LoopMarkedCoverDebt
/-!
# A single chronological level costs three Gram rows per occupied site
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

def coefficient (d : ℕ+) := 3 * (copies d)^2 / 2

lemma coefficient_nn (d : ℕ+) : 0 ≤ coefficient d := by unfold coefficient; positivity

lemma packet_mass (d : ℕ+) (y : ℝ) :
    mass d y = coefficient d * |y| := by rw [mass,coefficient];ring

lemma charge_at (a b : Fin n) :
    paidAt (stage g p R w u) x (.inr (a,b)) ≤
      (if x = a then mass d (R u a b) else 0) +
      (if x = b then mass d (R u a b) else 0) := by
  change (if x ∈ ({a,b} : Finset (Fin n)) then mass d (R u a b) else 0) ≤ _
  have z : 0 ≤ mass d (R u a b) := (norm_nonneg _).trans (mass_covers _)
  simp only [mem_insert,mem_singleton]
  split_ifs <;> first | linarith only [z] | tauto

lemma active_sum :
    ∑ v, paidAt (stage g p R w u) x v ≤ mass d (R u x x) +
      ((∑ j, mass d (R u x j)) + ∑ i, mass d (R u i x)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  refine add_le_add ?_ (le_trans (sum_le_sum (fun i _ =>
    sum_le_sum (fun j _ => charge_at g p R w x u i j))) ?_)
  · change (∑ i, if x ∈ ({i} : Finset (Fin n)) then mass d (R u i i) else 0) ≤ _
    simp
  simp only [sum_add_distrib]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j => if x=i then mass d (R u i j) else 0)]
  simp

theorem at_level {L : ℝ} (k : symmetric (R u)) (y : ∀ j, ∑ i, |R u j i| ≤ L) :
    ∑ v, paidAt (stage g p R w u) x v ≤ 3*(coefficient d*L) := by
  have b := mul_le_mul_of_nonneg_left (y x) (coefficient_nn d)
  have c : (∑ j, mass d (R u x j)) ≤ coefficient d * L := by
    simpa only [packet_mass,← mul_sum] using b
  have t : (∑ i, mass d (R u i x)) = ∑ i, mass d (R u x i) :=
    sum_congr rfl fun i _ => by rw [k i x]
  have a : mass d (R u x x) ≤ coefficient d * L :=
    (single_le_sum (f:=fun j => mass d (R u x j))
      (fun j _ => (norm_nonneg _).trans (mass_covers _)) (mem_univ x)).trans c
  refine (active_sum g p R w x u).trans ?_
  rw [t]
  linarith

#print axioms coefficient_nn
#print axioms packet_mass
#print axioms charge_at
#print axioms active_sum
#print axioms at_level
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

