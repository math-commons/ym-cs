import LoopMarkedPairSumInventory
/-!
# Reducing the occupation condition to two explicit scalar inequalities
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

def due (k : Item n h) :=
  let s := stock g D p R w
  3*‖(s k).scalar‖*(s k).cost +
    if settled p w k then
      10*(s k).cost * Rod.impact s k (Rod.round univ level k)
    else 2*(s k).cost

def toll (i : Fin n) :=
  ∑ k, Rod.toll (stock g D p R w) i k

def Price : Prop := (∀ u i j, 3*|R u i j|/2 ≤ 1) ∧
  ∀ i, toll g D p R w i ≤ Real.log d.val

variable (h₀ : Price g D p R w)
include h₀ in
theorem all_paid :
    Rod.Budget p (Panel.factor d) (stock g D p R w) univ d level (due g D p R w) := by
  refine ⟨?_,h₀.2,?_⟩
  · intro k _
    rcases k with i|⟨u,i|⟨i,j⟩⟩
    · change ‖(0:ℂ)‖ ≤ 1
      simp
    · change ‖scalar (R u i i)‖ ≤ _
      rw [scalar_norm]
      exact h₀.1 _ _ _
    exact (couple_rate g (R u i j) (w i j)).trans (h₀.1 _ _ _)
  intro k _
  dsimp only [due]
  split
  next a => exact Or.inr ⟨stock_balance _ _ _ _ _ _ a,le_rfl⟩
  next => exact Or.inl le_rfl

include h₀ in
theorem resolution {F : Series (Fin m)}
    (h : F = ∑ u, polynomial (Panel.labels g) (R u)) :
    Rod.Resolution p g D F (stock g D p R w) univ level (due g D p R w) := by
  refine ⟨all_paid _ _ _ _ _ h₀,?_⟩
  intro U _
  rw [stock_sum,h]

#print axioms due
#print axioms Price
#print axioms all_paid
#print axioms resolution
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

