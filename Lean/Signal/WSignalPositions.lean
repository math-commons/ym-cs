import WSignalMean
import WSignedPair
/-!
# Common translation for normalized uncut pairs at arbitrary dates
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
open YMCS.Torus.Bridge YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
variable {θ : ℝ}
open YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
  YMCS.Torus.WilsonLoop.Time.Separation
variable {N : Shape} {f : Bump}
open YMCS.Torus.WilsonLoop.Profile YMCS.Marked YMCS.Torus.WilsonLoop.Marked.Ball.Selection
open PairSum LatticePaths
variable {a k L : ℕ} {β A B : ℝ} {Q : Site N → Site N → ℝ}
  (p : PairTest N β k a θ A B Q)

lemma mean_invariant (x : Site N) :
    shapeMean β k (squareLoop x 0 1 a) = unitMean N β k a := by
  have t := slide_law β k x (rectangle (0:Site N) 0 1 a a).continuous
  simp only [traced_shift,zero_add] at t
  exact t

lemma paired (x y : Site N) :
    relative β k (squareLoop x 0 1 a) (squareLoop y 0 1 a) =
      positions β k a a x y := by
  rw [Selection.relative,mean_invariant,mean_invariant]
  have e (U : Field N) :
      fieldAt β k a y U * fieldAt β k a x U =
      (squareLoop x 0 1 a).value U * (squareLoop y 0 1 a).value U /
        (unitMean N β k a * unitMean N β k a) := by
    rw [mul_comm,fieldAt,fieldAt,div_mul_div_comm]
    rfl
  simp only [Time.Separation.positions,e,expectation,← mul_div_assoc,integral_div]
  ring

lemma rebased_kernel (x y : Site N) (t : ℤ) (e : x 2-y 2 = (t:ZMod (N 2).val)) :
    relative β k (squareLoop x 0 1 a) (squareLoop y 0 1 a)-1 =
      Momentum.kernel N β k a t (Time.Separation.base x-Time.Separation.base y) := by
  rw [paired,sites_pair x y t e]
  rfl

#print axioms mean_invariant
#print axioms paired
#print axioms rebased_kernel
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
