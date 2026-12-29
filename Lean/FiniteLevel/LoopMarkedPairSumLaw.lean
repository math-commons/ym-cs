import LoopMarkedRodLaw
/-!
# A single central polynomial from all rooted logarithmic jets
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


variable (c : Fin m → ℂ) (q : Fin m → Fin m → ℂ)
    (x : Fin m → ℂ) (i j : Fin m)

def pairLetter (i j : Fin m) (z : ℂ) :=
  atom (Finsupp.single i 1 + Finsupp.single j 1) z

def joint := (∑ i, Square.letter i (c i)) + ∑ i, ∑ j, pairLetter i j (q i j/2)
def evaluateAt := (∑ i, x i*c i) + ∑ i, ∑ j, (x i * x j) * (q i j/2)

lemma read (hx : disk x) : ev x (joint c q) = evaluateAt c q x := by
  rw [ev_eq _ hx,joint,map_add,map_sum,map_sum]
  simp only [Square.letter,pairLetter,map_sum,Slot.read_atom,Value.prod,Occurrence.point,
    evaluateAt]

lemma joint_zero : ev 0 (joint c q) = 0 := by
  rw [read c q 0 (by intro; simp)]
  simp [evaluateAt]

lemma row_column (f : Fin m → Fin m → ℂ) (s : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = f i i + 2*(∑ j ∈ univ.erase i, f i j) +
      ∑ a ∈ univ.erase i, ∑ b ∈ univ.erase i, f a b := by
  rw [← add_sum_erase univ (fun j => ∑ k, f j k) (mem_univ i),
    ← add_sum_erase univ (fun j => f i j) (mem_univ i)]
  have g (a : Fin m) : (∑ b, f a b) = f i a + ∑ b ∈ univ.erase i, f a b := by
    rw [← add_sum_erase univ (f a) (mem_univ i),s a i]
  simp_rw [g,sum_add_distrib]
  ring

#print axioms read
#print axioms joint_zero
#print axioms row_column
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

