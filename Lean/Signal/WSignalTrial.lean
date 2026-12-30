import WSignalMatch
/-!
# From signed arbitrary-site comparisons to the finite momentum trial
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

theorem assembleTrial (o : Site N) (Q : Site N → Site N → ℝ)
    (e : ∀ c, (N c).val = L) (size : 8*a ≤ L) (d : 0 < θ) (s : θ < 1/4)
    (u : Support θ f)
    (energy : A ≤ avg2 (sampleLaw f N θ) (fun i j => Q (o+ground i) (o+ground j)))
    (t : PairTest N β k a θ A B Q) :
    Momentum.Trial N β k a f θ A B (fun i j => Q (o+ground i) (o+ground j)) := by
  refine ⟨energy,?_,?_⟩
  · intro i j _ x y _ _
    obtain ⟨m,b⟩ := date_gap o i j x y d s
    exact t.near _ _ _ m b
  intro i j g x y hx hy
  exact matched t e size d s u o i j x y g hx hy

#print axioms assembleTrial
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
