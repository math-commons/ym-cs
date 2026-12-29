import HaarMass
/-!
# Sharp leading asymptotics on the rounded thermal grid
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open Chosen Charts
variable {P : Plan l 1} {k i n d m : ℕ} {δ t J ρ s p w q : ℝ} {ht : 0 < t}
    {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {I : Laws M}
    {X : ℕ → Record}
open Extract
namespace HaarCost
variable {x : Record} {D θ c b E κ u : ℝ} {R : Shape3} {γ : Grid D θ k l.val}

def levelLog (k : ℕ) := Real.log (k:ℝ)
def terminal (D θ : ℝ) (k : ℕ) := (k:ℝ) / (π * Level.ratio D θ k)

lemma log_grows : Tendsto levelLog atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma log_pos : ∀ᶠ k in atTop, 0 < levelLog k :=
  log_grows.eventually (eventually_gt_atTop 0)

theorem height_limit (hd : 0 < D) (ht : 0 < θ) :
    Tendsto (fun k => (Level.height D θ k:ℝ) / levelLog k) atTop (𝓝 (D / θ)) := by
  have z : Tendsto (fun k => D/θ + 2/levelLog k) atTop (𝓝 (D/θ)) := by
    simpa using (tendsto_const_nhds (x := D/θ)).add
      ((tendsto_const_nhds (x := (2:ℝ))).div_atTop log_grows)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z ?_ ?_
  · filter_upwards [log_pos] with k hk
    have h₀ := Nat.le_ceil (D*levelLog k / (2*θ))
    rw [le_div_iff₀ hk,Level.height]
    push_cast
    unfold Level.u
    rw [div_mul_eq_mul_div]
    unfold levelLog at *
    rw [show D*Real.log (k:ℝ)/θ = 2*(D*Real.log (k:ℝ)/(2*θ)) by ring]
    exact mul_le_mul_of_nonneg_left h₀ (by norm_num)
  filter_upwards [log_pos] with k hk
  have h₀ := Nat.ceil_lt_add_one (by positivity : 0 ≤ D*levelLog k / (2*θ))
  rw [div_le_iff₀ hk,Level.height]
  push_cast
  rw [add_mul,div_mul_cancel₀ _ hk.ne',div_mul_eq_mul_div]
  unfold Level.u
  unfold levelLog at *
  rw [show D*Real.log (k:ℝ)/θ = 2*(D*Real.log (k:ℝ)/(2*θ)) by ring]
  linarith only [h₀]

theorem ratio_limit (hd : 0 < D) (ht : 0 < θ) :
    Tendsto (Level.ratio D θ) atTop (𝓝 θ) := by
  have z := (tendsto_const_nhds (x := D)).div (height_limit hd ht) (by positivity)
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ hd.ne'] at z
  refine z.congr' ?_
  filter_upwards with k
  exact div_div_eq_mul_div D _ _

#print axioms height_limit
#print axioms ratio_limit

end HaarCost

end YMCS.Level.PureGuard
