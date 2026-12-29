import LoopMarkedCoverShell
/-!
# A geometric distortion inequality implies a containing-interval bound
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

def Spread (σ μ κ : ℝ) : Prop := ∀ i j x,
  x ∈ (w i j).hull → μ * distance q x i ≤ κ + σ * distance q i j

variable (sp : Spread p w q σ μ κ) (l₀ : 0 ≤ L)

include sp in
lemma cover_term :
    (if x ∈ (w i j).hull then |A i j| else 0) ≤
      Real.exp κ * kernelAt l μ (q x) (q i) * (Real.exp (σ * distance q i j) * |A i j|) := by
  split
  next y =>
    rw [← mul_assoc,kernelAt,← Real.exp_add,← Real.exp_add]
    refine le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp ?_)
    have h := sp i j x y
    unfold distance at *
    linarith only [h]
  unfold kernelAt
  positivity

include mu multi b g sp l₀ in
theorem cover_bound :
    halo p w x A ≤ Real.exp κ * (3*B*siteFee l μ) * L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (counted_shell q x mu multi b) (Real.exp_pos _).le) l₀)
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (g i)
    (show 0 ≤ Real.exp κ * kernelAt l μ (q x) (q i) by unfold kernelAt; positivity))
  rw [mul_sum]
  exact sum_le_sum fun j _ => cover_term _ _ _ _ i j x sp

#print axioms Spread
#print axioms cover_term
#print axioms cover_bound
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

