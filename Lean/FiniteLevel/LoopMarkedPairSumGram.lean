import LoopMarkedPairSumRecover
/-!
# Physical Gram matrices and the full symmetric SU(2) coefficient tensor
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

def gram (i j : Fin n) := ε^2 * pairing (U i).p (U j).p

def diagonal (i : Fin m) : ℂ :=
  if Ink.left e i = Ink.right e i then -((3*A (slot e i) (slot e i) : ℝ):ℂ)/2 else 0

def entries (i j : Fin m) :=
  (A (slot e i) (slot e j) : ℂ) *
    casimir (Ink.left e i) (Ink.right e i) (Ink.left e j) (Ink.right e j)

def polynomial := joint (diagonal e A) (entries e A)
def symmetric : Prop := ∀ i j, A i j = A j i

lemma gram_symmetric : symmetric (gram U) := by
  intro i j
  rw [gram,gram,pairing,pairing]
  congr 1
  apply sum_congr rfl
  intro _ _
  rw [mul_comm]

lemma entries_symm (h : symmetric A) (i j : Fin m) :
    entries e A i j = entries e A j i := by
  rw [entries,entries,h (slot e i) (slot e j),casimir,casimir]
  congr 1
  apply sum_congr rfl
  intro _ _
  rw [mul_comm]

lemma physical :
    Ink.assemble (fun i => perSlot (U ∘ slot e) (Ink.left e) (Ink.right e) i) =
      polynomial e (gram U) := by
  have x : singleEntry (U ∘ slot e) (Ink.left e) (Ink.right e) = diagonal e (gram U) := by
    funext i
    unfold singleEntry Model.fullLead diagonal gram
    simp only [Function.comp_apply]
    split
    · push_cast
      ring
    rfl
  unfold perSlot
  rw [x]
  exact recovered _ _ M (entries_symm e _ (gram_symmetric U))

#print axioms gram_symmetric
#print axioms entries_symm
#print axioms physical
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

