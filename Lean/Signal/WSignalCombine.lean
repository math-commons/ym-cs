import WSignalWhite
/-!
# Weighted fields and their real Gram energies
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

namespace Signal
open scoped RealInnerProductSpace
variable {M : Shape} {l : ℕ+} {ε δ : ℝ} {n : ℕ}
    (P Q : Ball.Map (Free l M))
    (u : Space2 l M)
    (U : Fin n → Model l M ε δ)
    (w : Fin n → ℝ)

def combineRows (U : Fin n → Model l M ε δ) (w : Fin n → ℝ) :=
  ∑ i, w i • rowSignal U i

def collected (w : Fin n → ℝ) (A : PairSum.MatrixAt n) :=
  ∑ i, ∑ j, w i * w j * A i j

lemma combine_read :
    ⟪combineRows U w,u⟫ = ∑ i, w i * (ε * ((U i).p u.ofLp) 0) := by
  simp only [combineRows,sum_inner,real_inner_smul_left,rowSignal,vector_read]

lemma combine_pair :
    ‖combineRows U w‖^2 = collected w (PairSum.gram U) := by
  rw [← real_inner_self_eq_norm_sq,combineRows,sum_inner,collected]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,row_pair,mul_assoc,mul_left_comm]

#print axioms collected
#print axioms combine_read
#print axioms combine_pair
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
