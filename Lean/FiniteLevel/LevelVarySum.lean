import LevelVarySite
/-!
# A spatially summable bound for sparse changes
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

lemma linksPrice_sum (L : Finset (Site M × Axis)) (hr : 0 < r) :
    ∑ x, linksPrice L r x ≤ L.card * Mixed.volume r := by
  unfold linksPrice
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  let f (x : Site M) : AngleSlot M := ((x,0),0)
  have sub : Function.Injective f := fun _ _ e => congrArg (fun y : AngleSlot M => y.1.1) e
  calc
    _ = ∑ x, Mixed.point i.1 r (f x) :=
      sum_congr rfl fun _ _ => by unfold Mixed.point fineMark f; rw [dist_comm]
    _ = ∑ j ∈ univ.image f, Mixed.point i.1 r j := (sum_image sub.injOn).symm
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)).trans
      (Mixed.single hr _)

theorem vary_total (hr : 0 < r) (hK : 0 ≤ K) {G : Dens M} (g : pays hr.le K G)
    {u v : AngleSlot M → ℝ} (he : 0 ≤ ε)
    (hu : ∀ i, |u i| ≤ 1/2) (hv : ∀ i, |v i| ≤ 1/2)
    (hd : ∀ i, |u i - v i| ≤ ε) (off : ∀ i : AngleSlot M, i.1 ∉ L → u i = v i) :
    ‖SeriesGradient.total G u - SeriesGradient.total G v‖ ≤
      2 * ε * (L.card * Mixed.volume r) * K := by
  unfold SeriesGradient.total
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x, 2 * ε * linksPrice L r x * K := by
      apply sum_le_sum
      intro x _
      exact (vary_site x hr (G x) (u := fun i => u i) (v := fun i => v i)
        he (by simpa using hu) (by simpa using hv) (by simpa only [← Complex.ofReal_sub,
          Complex.norm_real,Real.norm_eq_abs] using hd)
        (fun i hi => congrArg Complex.ofReal (off i hi))).trans
        (mul_le_mul_of_nonneg_left (g x)
          (mul_nonneg (by positivity) (linksPrice_nonneg _ _ _)))
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (linksPrice_sum L hr) (by positivity)) hK

#print axioms linksPrice_sum
#print axioms vary_total

end YMCS.Level.PureGuard
