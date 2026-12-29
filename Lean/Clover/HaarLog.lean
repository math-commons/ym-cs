import HaarHeight
/-!
# The logarithmic price per free Haar link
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

lemma terminal_eq (g : Grid D θ k l.val) :
    betaAt g.scheme 0 = terminal D θ k := by
  rw [betaAt,g.coupling,pow_zero,mul_one]
  rfl

theorem terminal_log (hd : 0 < D) (ht : 0 < θ) :
    Tendsto (fun k => log (terminal D θ k) / levelLog k) atTop (𝓝 1) := by
  have w : Tendsto (fun k => π*Level.ratio D θ k) atTop (𝓝 (π*θ)) :=
    tendsto_const_nhds.mul (ratio_limit hd ht)
  have z := (w.log (by positivity)).div_atTop log_grows
  have e : Tendsto (fun k => 1 - Real.log (π*Level.ratio D θ k) / levelLog k) atTop (𝓝 1) :=
    by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub z
  refine e.congr' ?_
  filter_upwards [w.eventually (lt_mem_nhds (show (0:ℝ) < π*θ by positivity)),log_pos,
    eventually_gt_atTop (0:ℕ)] with k hp hk hk'
  rw [terminal,Real.log_div (by positivity) hp.ne',sub_div]
  change 1 - _ = levelLog k / levelLog k - _
  rw [div_self hk.ne']

theorem link_log (hd : 0 < D) (ht : 0 < θ) (b : ℝ) :
    Tendsto (fun k => (b - 3 * log (√(terminal D θ k))) / levelLog k)
      atTop (𝓝 (-(3/2))) := by
  have z := (tendsto_const_nhds (x := b)).div_atTop log_grows
  have u := z.sub ((tendsto_const_nhds (x := (3/2:ℝ))).mul (terminal_log hd ht))
  rw [mul_one,zero_sub] at u
  refine u.congr' ?_
  filter_upwards [(ratio_limit hd ht).eventually (lt_mem_nhds ht)] with k hp
  rw [Real.log_sqrt (by unfold terminal; positivity)]
  ring

#print axioms terminal_log
#print axioms link_log

end HaarCost

end YMCS.Level.PureGuard
