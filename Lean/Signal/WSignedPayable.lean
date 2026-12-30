import WSignedPrices
/-! Every comparison cost is small on one common tail of depths at each fixed small period. -/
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

open ScoreRows.Propagation.Assembly
namespace Signal
open PairSum
open YMCS.Torus.WilsonLoop.Profile
open YMCS.Torus.WilsonLoop.Marked.Ball.Selection
variable {l : ℕ+} {m H : ℝ} (s : Scale l m H) (δ w b σ : ℝ) (d : ℕ+)
    {β x α z A B C ε : ℝ} {a n N j h : ℕ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial (Setup)
variable {τ η ρ θ : ℝ} {k : ℤ} (P : Setup l τ k)

variable {W : ℝ}

theorem payable (H' : ℝ) (g : 2 ≤ l.val) (e : 0 < η) (y : 0 < h) (u : 0 < α)
    (p : 0 < ρ) (o : 0 < A) (a : A ≤ 1)
    (c : 3*cost P W*ρ ≤ 1) (q : coefficient d * (3*cost P W*ρ) ≤ 1)
    (r : goodAngle P W (3*cost P W*ρ) A x d h α) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, ∀ N,
      Prices P W η H' (10*h/z) (localPower l η h α ρ) (tolerance x α)
        (cutoff ρ α z) A (cost P W*α*z) (3*cost P W*ρ) d n N (side l h (10*α) n) := by
  have f := cost_pos P W
  filter_upwards [fee_late d P g y u r,
    exit_late P (H:=H') e y u p (show 0 < A^2/400 by positivity),
    small_product α p, small_product (128*(cost P W*α)) o,
    small_product ((cost P W*α)*(1+Real.log 8)) (show 0 < A/100 by positivity),
    self_mem_nhdsWithin] with z v m j s b lz
  have z₀ : 0 < z := lz
  have t : 0 ≤ cost P W*α*z := by positivity
  filter_upwards [v] with n e₀
  intro N
  refine ⟨r.1,o,a,t,by linarith only [s],c,q,fun _ i => cap_log _ _ _ _ y z₀ u i,
    fun _ i j₁ => resolved f.le z₀ u j.le i j₁,?_,?_⟩
  · intro j i e
    exact (far t i e).trans (by linarith only [b])
  · intro j i e
    unfold transferError
    linarith only [e₀,m N j i e]

#print axioms payable

end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
