import LevelVaryMark
/-!
# Absolute analytic variation at one anchor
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
variable {L : Finset (Site M × Axis)}

theorem vary_site (x : Site M) (hr : 0 < r) (T : OutputSeries M)
    {u v : Config M} (he : 0 ≤ ε)
    (hu : ∀ i, ‖u i‖ ≤ 1/2) (hv : ∀ i, ‖v i‖ ≤ 1/2)
    (hd : ∀ i, ‖u i - v i‖ ≤ ε) (off : ∀ i : AngleSlot M, i.1 ∉ L → u i = v i) :
    ‖Hol.eval T u - Hol.eval T v‖ ≤
      2 * ε * linksPrice L r x * cost (w (fineMark M) hr.le {locate x}) T := by
  have su : HasSum (fun m => Hol.mon T m u) (Hol.eval T u) :=
    (Hol.series _ fun i => (hu i).trans (by norm_num)).hasSum
  have sv : HasSum (fun m => Hol.mon T m v) (Hol.eval T v) :=
    (Hol.series _ fun i => (hv i).trans (by norm_num)).hasSum
  rw [← (su.sub sv).tsum_eq]
  refine tsum_of_norm_bounded ((SpatialCost.converges _ _).hasSum.mul_left _) fun m => ?_
  by_cases e : Hol.mon T m u = Hol.mon T m v
  · rw [e,sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (linksPrice_nonneg _ _ _))
      (mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _))
  have b := product_half (slots m) (u := fun i => u i.1) (v := fun i => v i.1)
    he (fun i => hu i.1) (fun i => hv i.1) (fun i => hd i.1)
  rw [Hol.mon,Hol.mon,← mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans ?_
  exact (le_mul_of_one_le_right (by positivity) (mon_charge x hr T m off e)).trans_eq (by ring)

#print axioms vary_site

end YMCS.Level.PureGuard
