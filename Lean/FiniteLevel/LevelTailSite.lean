import LevelTailWeighted
/-!
# Summing the two-scale cancellation within a single analytic density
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
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {u v : Config M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Higher
def rowDiff (T : OutputSeries M) (u v : Config M) (s : ℝ) :=
  Hol.eval T (stretch u s) - Hol.eval T (stretch v s)

theorem Change.sum (z : Change u v o a b ε) (T : OutputSeries M) (hs : 0 ≤ s) (sm : s ≤ 1) :
    HasSum (fun m => piece T m u v s) (rowDiff T u v s) := by
  have y (w : Config M) (h : ∀ i, ‖w i‖ ≤ 1/2) : ∀ i, ‖stretch w s i‖ ≤ 1 := by
    intro i
    rw [stretch,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
    exact mul_le_one₀ sm (norm_nonneg _) ((h _).trans (by norm_num))
  exact (Hol.series T (y u z.left)).hasSum.sub (Hol.series T (y v z.right)).hasSum

theorem Change.site (z : Change u v o a b ε) (ha : 0 < a) (hb : 0 ≤ b) (he : 0 ≤ ε)
    (h : 0 < t) (sm : t ≤ 1) (x : Site M) (T : OutputSeries M) :
    ‖comb t (rowDiff T u v)‖ ≤ 28*t^2*ε*b*exp (-(a/2)*dist (locate x) (locate o)) *
      cost (w (fineMark M) ha.le {locate x}) T := by
  have y : HasSum (fun m => comb t (piece T m u v)) (comb t (rowDiff T u v)) :=
    (((z.sum T zero_le_one le_rfl).const_smul (t^2)).sub
      ((z.sum T h.le sm).const_smul (2-t))).add
      ((z.sum T (half_pos h).le ((half_le_self h.le).trans sm)).const_smul (4*(1-t)))
  rw [← y.tsum_eq]
  exact tsum_of_norm_bounded ((SpatialCost.converges _ _).hasSum.mul_left _)
    (z.term ha hb he h sm x T)

#print axioms Change.site

end Higher

end YMCS.Level.PureGuard
