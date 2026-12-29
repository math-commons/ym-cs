import LoopMarkedCoverSpread
/-!
# Cross-contour charges decay at the actual scaled separation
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


variable {l : ℕ+} {σ μ κ τ ξ : ℝ} (p : Panel.Rule n)
    (w : ∀ i j : Fin n, Choice p i j)
    (q : Fin n → Site (fine l M))
    (A : MatrixAt n) (i j x : Fin n)
variable {L B : ℝ} {u : Fin n → Axis} (g : Row σ q A L)
    (mu : 0 < μ) (multi : Multiplicity q u B) (b : 0 ≤ B)

def Far (σ r : ℝ) := ∀ i j, ¬ (w i j).claimed → r ≤ σ * distance q i j

variable {x₀ : ℝ} (sep : Far p w q σ x₀)

include sep in
lemma far_term :
    (if (w i j).claimed then 0 else |A i j|) ≤
      Real.exp (-x₀) * (Real.exp (σ*distance q i j) * |A i j|) := by
  split
  · positivity
  next h =>
    rw [← mul_assoc,← Real.exp_add]
    exact le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (by linarith only [sep i j h]))

include sep g in
theorem far_cost :
    residue p w A ≤ n * (Real.exp (-x₀) * L) := by
  have k (i : Fin n) :
      (∑ j, if (w i j).claimed then 0 else |A i j|) ≤ Real.exp (-x₀) * L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (g i) (Real.exp_pos _).le)
    rw [mul_sum]
    exact sum_le_sum fun j _ => far_term _ _ _ _ _ _ sep
  simpa [residue] using sum_le_sum (s:=univ) (fun i _ => k i)

#print axioms Far
#print axioms far_term
#print axioms far_cost
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

