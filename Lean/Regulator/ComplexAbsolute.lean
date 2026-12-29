import SparseDifference
import AnalyticEvaluation
/-! Complex evaluation of an absolute series on the open unit polydisc. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open scoped ENNReal
namespace Hol
variable {J : Type} [Fintype J] (T : Series J) (m : J →₀ ℕ)

def mon (z : J → ℂ) := entry m T * ∏ i ∈ slots m, z i.1
def eval (z : J → ℂ) := ∑' m, mon T m z

omit [Fintype J] in
lemma mon_le {z : J → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) : ‖mon T m z‖ ≤ ‖entry m T‖ := by
  rw [mon,norm_mul,norm_prod]
  exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
    fun i _ => hz i.1)

omit [Fintype J] in
lemma series {z : J → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) :
    Summable (fun m => mon T m z) :=
  (absolute T).1.of_norm_bounded fun m => mon_le T m hz

omit [Fintype J] in
lemma agrees (x : J → ℝ) (h : ∀ i, |x i| ≤ 1) :
    eval T (fun j => x j) = evaluate (unitPoint x h) T := eval_eq _ _ h

def multi {n : ℕ} (e : (slots m).card = n) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => J → ℂ) ℂ :=
  entry m T • (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun i => ContinuousLinearMap.proj ((Finset.equivFinOfCardEq e).symm i).val.1)

lemma multi_bound {n : ℕ} (e : (slots m).card = n) : ‖multi T m e‖ ≤ ‖entry m T‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro x
  change ‖entry m T * ∏ i, x i ((Finset.equivFinOfCardEq e).symm i).val.1‖ ≤ _
  rw [norm_mul,norm_prod]
  exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _)
    (fun i _ => norm_le_pi_norm _ _)) (norm_nonneg _)

omit [Fintype J] in
lemma diagonal {n : ℕ} (e : (slots m).card = n) (z : J → ℂ) :
    multi T m e (fun _ => z) = mon T m z := by
  change entry m T * ∏ i, z ((Finset.equivFinOfCardEq e).symm i).val.1 = _
  rw [mon,(Finset.equivFinOfCardEq e).symm.prod_comp (fun i => z i.val.1),
    Finset.prod_coe_sort (slots m) (fun i => z i.1)]

def expansion : FormalMultilinearSeries ℂ (J → ℂ) ℂ :=
  fun n => ∑' m : SeriesGradient.fiber J n, multi T m.val (n := n) m.property

lemma converges : Summable fun n => ‖expansion T n‖ := by
  have h := (absolute T).1.hasSum.tsum_fiberwise (fun m => (slots m).card)
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) ?_ h.summable
  intro n
  exact tsum_of_norm_bounded ((absolute T).1.subtype (· ∈ SeriesGradient.fiber J n)).hasSum
    (fun _ => multi_bound _ _ _)

lemma multi_sum (n : ℕ) : Summable fun m : SeriesGradient.fiber J n =>
    multi T m.val (n := n) m.property :=
  ((absolute T).1.subtype (· ∈ SeriesGradient.fiber J n)).of_norm_bounded fun _ => multi_bound _ _ _

set_option maxHeartbeats 700000 in
lemma on_ball : HasFPowerSeriesOnBall (eval T) (expansion T) 0 1 := by
  refine ⟨?_,one_pos,?_⟩
  · have e := (expansion T).le_radius_of_summable_norm (r := 1) (by simpa using converges T)
    simpa using e
  intro z h
  simp only [Metric.mem_eball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_one] at h
  have a := (series T (z := z) (fun i => (norm_le_pi_norm z i).trans h.le)).hasSum.tsum_fiberwise
    (fun m => (slots m).card)
  rw [zero_add]
  refine a.congr_fun ?_
  intro n
  have t := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => J → ℂ) ℂ
    (fun _ => z)).hasSum (multi_sum T n).hasSum
  exact (t.congr_fun (g := fun m : SeriesGradient.fiber J n => mon T m.val z)
    (fun m => (diagonal T _ m.property z).symm)).tsum_eq.symm

theorem regular {z : J → ℂ} (h : ‖z‖ < 1) : AnalyticAt ℂ (eval T) z := by
  apply (on_ball T).analyticOnNhd z
  simpa only [Metric.mem_eball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_one]

end Hol

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
