import WSignalOrthogonal
/-!
# A spatial and temporal average keeps the full diagonal signal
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
variable {L : ℕ+} {a w J p : ℕ} (u : 4*a < L.val) (pos : 0 < w)
  (m : width w J ≤ a) (room : 3*a*p < L.val)
open YMCS.Marked.FiniteLevel.MixedUV.Axial LatticePaths

variable {ι : Type} [Fintype ι] (X : ι → Fourier.Point L) (c : ι → ℝ)
    (norm : ∑ j, c j = 1)
    (small : ∀ j, c j ≠ 0 → ∀ k, (X j k).val < w)

def sample (a r : ℕ) (j : ι) :
    Panel.Family (Torus.cube L) (PairSum.squareLoop (0:Fourier.Point L) 0 1 a).word.length :=
  Panel.single (PairSum.squareLoop (origin L a r + X j) 0 1 a)

include u pos m room small norm in
lemma sample_response (r s : Fin p) :
    source (sample X a r.val) c (horizontal (profile (L:=L) a w J s.val)) =
      if r = s then (a:ℝ)*J else 0 := by
  simp only [source,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  conv_rhs => rw [← one_mul (ite (r=s) ((a:ℝ)*J) 0),← norm,sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases d : c j = 0
  · rw [d,zero_mul,zero_mul]
  exact congrArg (c j * ·) (read_trial u pos m room r s _ (small j d))

#print axioms sample
#print axioms sample_response
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
