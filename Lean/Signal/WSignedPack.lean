import WSignedLayout
/-! The same nonempty space-time window works throughout the tail at fixed physical period. -/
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

variable {p L : ℕ} {ρ : ℝ}

lemma layout_tail (g : 2 ≤ l.val) (y : 0 < h)
    (u : 0 < α) (b : 8*α ≤ 1) (e : 3*α*p < 1) (v : 0 < ρ) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop,
      Layout p (side l h (10*α) n) (gridSize l h n) ρ α z (cutoff ρ α z) := by
  have t := cutoff_limit v u
  have r := t.sqrt
  rw [Real.sqrt_zero] at r
  filter_upwards [t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    r.eventually (gt_mem_nhds (half_pos u)),small_product (4*α) v,
    self_mem_nhdsWithin] with z d m i z₀
  have o : 0 < cutoff ρ α z := Real.exp_pos _
  have h₁ := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (gridSize_grows g y)
  filter_upwards [(h₁.const_mul_atTop u).eventually (eventually_ge_atTop 2),
    (h₁.const_mul_atTop (sq_pos_of_pos o)).eventually (eventually_ge_atTop 1)]
    with n h₂ h₃
  rw [grid_side]
  obtain ⟨a,b,c,f⟩ := layout_floor u b e (L:=gridSize l h n) h₂
  exact ⟨o,d,h₃,u,z₀,rfl,m.le,i.le,a,b,c,f⟩

#print axioms layout_tail

end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
