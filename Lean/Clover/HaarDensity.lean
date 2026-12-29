import HaarLog
/-!
# Both sides of the gauge tree bound have the same fourth order logarithmic price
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

def price (D θ v : ℝ) := 3 * (D/θ)^3 * v

def chargeOn (D θ v C a b : ℝ) (k : ℕ) :=
  let V := (Level.height D θ k:ℝ)^3 * v
  C*V + (2*V+a)*(b - 3 * log (√(terminal D θ k)))

theorem cost_limit (hd : 0 < D) (ht : 0 < θ) (v C a b : ℝ) :
    Tendsto (fun k => chargeOn D θ v C a b k / (levelLog k)^4) atTop
      (𝓝 (-price D θ v)) := by
  have V := ((height_limit hd ht).pow 3).mul (tendsto_const_nhds (x := v))
  have Z := (tendsto_const_nhds (x := C)).div_atTop log_grows
  have A := (((tendsto_const_nhds (x := a)).div_atTop log_grows).div_atTop log_grows).div_atTop log_grows
  have result := (Z.mul V).add (((V.const_mul 2).add A).mul (link_log hd ht b))
  rw [show 0 * ((D/θ)^3*v) + (2*((D/θ)^3*v) + 0) * -(3/2) = -price D θ v by
    unfold price; ring] at result
  refine result.congr' ?_
  filter_upwards [log_pos] with k pos
  unfold chargeOn
  field_simp

theorem asymptotic (hd : 0 < D) (ht : 0 < θ) (v C b : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop,
      -slackLog (price D θ v + ε) k ≤ chargeOn D θ v (-C) 1 (-b) k ∧
      chargeOn D θ v C (-2) b k ≤ -slackLog (price D θ v - ε) k := by
  have x := (cost_limit hd ht v (-C) 1 (-b)).eventually
    (lt_mem_nhds (by linarith : -(price D θ v + ε) < -price D θ v))
  have y := (cost_limit hd ht v C (-2) b).eventually
    (gt_mem_nhds (by linarith : -price D θ v < -(price D θ v - ε)))
  filter_upwards [x,y,log_pos] with k f g p
  have pp : 0 < (levelLog k)^4 := by positivity
  have v₀ := (lt_div_iff₀ pp).mp f
  have v₁ := (div_lt_iff₀ pp).mp g
  rw [neg_mul] at v₀ v₁
  exact ⟨v₀.le,v₁.le⟩

#print axioms cost_limit
#print axioms asymptotic

end HaarCost

end YMCS.Level.PureGuard
