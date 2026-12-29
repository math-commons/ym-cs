import MonomialForm
open Finset Filter Topology
open scoped ContDiff Classical NNReal ENNReal
namespace YMCS.SeriesGradient
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation
noncomputable section
variable {J : Type} [Fintype J] (F : Series J) (m : J →₀ ℕ) (n : ℕ)

def fiber (J : Type) (n : ℕ) : Set (J →₀ ℕ) :=
  (fun m => (slots m).card) ⁻¹' {n}

def analyticForm : FormalMultilinearSeries ℝ (J → ℝ) ℂ :=
  fun n => ∑' m : fiber J n, mono F m.val (n := n) m.property

theorem mono_sum : Summable fun m : fiber J n => mono F m.val (n := n) m.property :=
  ((absolute F).1.subtype (· ∈ fiber J n)).of_norm_bounded fun _ => mono_norm _ _ _

theorem form_summable : Summable fun n => ‖analyticForm F n‖ := by
  have h := (absolute F).1.hasSum.tsum_fiberwise (fun m => (slots m).card)
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) ?_ h.summable
  intro n
  exact tsum_of_norm_bounded ((absolute F).1.subtype (· ∈ fiber J n)).hasSum
    (fun _ => mono_norm _ _ _)

lemma power_eval : HasFPowerSeriesOnBall (evaluateReal F) (analyticForm F) 0 1 := by
  refine ⟨?_,one_pos,?_⟩
  · have t := FormalMultilinearSeries.le_radius_of_summable_norm (analyticForm F) (r := 1)
      (by simpa using form_summable F)
    simpa using t
  intro u h
  simp only [Metric.mem_eball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_one] at h
  have hu (j) : |u j| ≤ 1 := (norm_le_pi_norm u j).trans h.le
  have a := (sum_terms F u hu).hasSum.tsum_fiberwise (fun m => (slots m).card)
  rw [zero_add]
  refine a.congr_fun ?_
  intro n
  have t := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => J → ℝ) ℂ
    (fun _ => u)).hasSum (mono_sum F n).hasSum
  exact (t.congr_fun (g := fun p : fiber J n => term F p.val u)
    (fun m => (mono_diag F _ m.property u).symm)).tsum_eq.symm

theorem analytic_eval {u : J → ℝ} (h : ‖u‖ < 1) : ContDiffAt ℝ ω (evaluateReal F) u := by
  apply AnalyticAt.contDiffAt
  apply (power_eval F).analyticOnNhd u
  simpa only [Metric.mem_eball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_one]

end
end YMCS.SeriesGradient
