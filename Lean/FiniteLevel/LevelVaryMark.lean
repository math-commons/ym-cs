import LevelVaryProduct
/-!
# Charge any changed monomial to a link of its support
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

def linksPrice (L : Finset (Site M × Axis)) (r : ℝ) (x : Site M) :=
  ∑ e ∈ L, point x r (e,0)

lemma linksPrice_nonneg (L : Finset (Site M × Axis)) (r : ℝ) (x : Site M) :
    0 ≤ linksPrice L r x := sum_nonneg fun _ _ => (exp_pos _).le

theorem mon_charge (x : Site M) (hr : 0 < r) (T : OutputSeries M)
    (m : AngleSlot M →₀ ℕ) {L : Finset (Site M × Axis)} {u v : Config M}
    (off : ∀ i : AngleSlot M, i.1 ∉ L → u i = v i) (hne : Hol.mon T m u ≠ Hol.mon T m v) :
    1 ≤ linksPrice L r x * (w (fineMark M) hr.le {locate x}).val m := by
  obtain ⟨i,hi,he⟩ : ∃ i ∈ m.support, i.1 ∈ L := by
    by_contra! hn
    apply hne
    refine congrArg (entry m T * ·) (prod_congr rfl ?_)
    intro j hj
    exact off _ (hn j.1 (mem_sigma.mp (show j ∈ m.support.sigma _ from hj)).1)
  have lower : point x r (i.1,0) ≤ linksPrice L r x :=
    single_le_sum (f := fun e => point x r (e,0)) (fun _ _ => (exp_pos _).le) he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right lower (SpatialCost.pos _ _))
  let U := ({locate x} : Set _) ∪ fineMark M '' (m.support : Set _)
  have inner : fineMark M (i.1,0) ∈ U := Or.inr ⟨i,hi,rfl⟩
  have near : locate x ∈ U := Or.inl rfl
  have h := Metric.dist_le_diam_of_mem (Set.toFinite U).isBounded near inner
  simp only [Mixed.point,w,← Real.exp_add]
  apply one_le_exp
  exact by rw [neg_mul,neg_add_eq_sub]; exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left h hr.le)

#print axioms mon_charge

end YMCS.Level.PureGuard
