import DepthImplicit

/-! Base of strong induction on the degree for arbitrary Wilson histories. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers VacuumDensity Mixed
variable {l : ℕ+} {M N : Shape} {τ r Z D t K : ℝ} {p : ℕ}
open YMCS.Variation Mixed.Susceptibility
open Continuation
open YMCS.Stationary YMCS.Stationary.Reduced Assembly.Moving
open YMCS.Variation.Depth

def Prior (l : ℕ+) (τ : ℝ) (p : ℕ) :=
  ∀ {M : Shape} (x y : ℕ → HistoryAt l τ M),
    Tendsto (fun i => (x i).n) atTop atTop → Tendsto (fun i => (y i).n) atTop atTop →
    Below p (fun i => (x i).action) (fun i => (y i).action)

lemma HistoryAt.origin_eq (x : HistoryAt l τ M) : x.action 0 = 0 := by
  have s := Inputs.solved x.live
  have g : Box (0 : Vars M) := by intro i; simp
  have z := (YMCS.Degrees.Jet.to_second _ (Mixed.expansion s 0) (VacuumDensity.correct _ _ g s)).1
  simpa [Mixed.diag,HistoryAt.action] using z

theorem prior_five (hl : 2 ≤ l.val) (ht : 0 < τ) (u : UniqueJet l τ 2)
    (w : UniqueJet l τ 3) : Prior l τ 5 := by
  intro N x y a b k e v
  interval_cases k
  · simp only [dAt,iteratedFDeriv_zero_apply,HistoryAt.origin_eq]
    exact YMCS.Variation.Depth.Joint.const _
  · have z (x : HistoryAt l τ N) : dAt 1 x.action v = 0 := by
      rw [iteratedFDeriv_one_apply]
      exact DFunLike.congr_fun (Infinitesimal.vacuum_slope (Inputs.solved x.live)) _
    exact (YMCS.Variation.Depth.Joint.const 0).congr
      (fun i => (z (x i)).symm) (fun i => (z (y i)).symm)
  · simp only [dAt,iteratedFDeriv_succ_apply_right]
    exact ⟨_,HistoryAt.second_limit hl ht a (a := v 0) (b := v 1)
      tendsto_const_nhds tendsto_const_nhds,
      HistoryAt.second_limit hl ht b (a := v 0) (b := v 1)
      tendsto_const_nhds tendsto_const_nhds⟩
  · obtain ⟨_,f⟩ := u N
    simp only [dAt,iteratedFDeriv_succ_apply_right]
    exact ⟨_,(f x a).third (v 0) (v 1) (v 2),(f y b).third (v 0) (v 1) (v 2)⟩
  · obtain ⟨_,f⟩ := w N
    simp only [dAt,iteratedFDeriv_succ_apply_right]
    exact ⟨_,(f x a).fourth (v 0) (v 1) (v 2) (v 3),
      (f y b).fourth (v 0) (v 1) (v 2) (v 3)⟩

lemma sites_fine (l : ℕ+) (M : Shape) : sites (fine l M) = (l.val:ℝ)^3 * sites M := by
  simp only [sites,Cells.volume_scale,Nat.cast_mul,Nat.cast_pow]

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
