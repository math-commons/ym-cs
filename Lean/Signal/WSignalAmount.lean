import WSignalFit
/-!
# A finite lower bound independent of lattice side and physical period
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
variable {L a p : ℕ} {α z ρ β₀ : ℝ}
  (d : 0 < θ) (v : θ < 1/2) (g : 1 ≤ θ^2*L)
  (w : 0 < α) (P : 0 < z) (e : θ = Real.exp (-ρ/(α*z)))
  (s : Real.sqrt θ ≤ α/2) (t : 4*α*z ≤ ρ) (side : α*L/2 ≤ a)

include w P t side in
theorem stack_price (b : 0 < β₀) (h : β₀ ≤ L/z) (hp : 0 < p) :
    ρ/(4096*p^2) ≤ (a:ℝ)*stack ρ α z/(100*β₀*p^2) := by
  have r := (show 0 ≤ 4*α*z by positivity).trans t
  have k : ρ*β₀/8 ≤ (a:ℝ)*stack ρ α z := calc
    _ ≤ ρ*(L/z)/8 := by gcongr
    _ = α*L/2 * (ρ/(4*α*z)) := by field_simp; ring
    _ ≤ _ := mul_le_mul side (stack_lower w P t) (by positivity) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg (p:ℝ)),show 0 ≤ ρ*β₀*p^2 by positivity]

#print axioms stack_price
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
