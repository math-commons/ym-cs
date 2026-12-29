import DepthContract
import DirectionalWard
import PairVacuum

/-! The actual normalized Hessian in the chart used by the Ward
identity. All histories on a fixed shape have the same limit. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers VacuumDensity Mixed
variable {l : ℕ+} {M N : Shape} {τ r Z D t K : ℝ} {p : ℕ}

open Schur.Depth YMCS.Variation

lemma mat_as_current {C : Schur.Cov M} (h : Schur.Positive C)
    (q : Mode M) (i j : Axis) :
    Schur.Window.mat C q i j = Schur.current C (fun _ => Schur.Window.unit j) q i := by
  rw [Schur.Window.current_apply h]
  simp [Schur.Window.unit]

lemma kernel_limit {C : ℕ → Schur.Cov M} {W : Schur.Cov M}
    (p : ∀ i, Schur.Positive (C i)) (u : Schur.Positive W)
    (z : Tendsto C atTop (𝓝 W)) (x : Site M) (i j : Axis) :
    Tendsto (fun n => Schur.Window.kernel (C n) x i j) atTop
      (𝓝 (Schur.Window.kernel W x i j)) := by
  unfold Schur.Window.kernel Schur.Window.rowCoef
  apply Filter.Tendsto.div_const
  refine tendsto_finsetSum _ fun q _ => ?_
  apply Filter.Tendsto.const_mul
  simp only [mat_as_current u,mat_as_current (p _)]
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (current_limit z u _) q) i

lemma HistoryAt.cov_pos (x : HistoryAt l τ M) : Schur.Positive x.C :=
  (Schur.history (tower_properties (data (Inputs.solved x.live)).2.1).1).2.1

lemma HistoryAt.to_cov (hl : 2 ≤ l.val) {x : ℕ → HistoryAt l τ M}
    (w : Tendsto (fun i => (x i).n) atTop atTop) :
    Tendsto (fun i => (x i).C) atTop (𝓝 (Schur.Depth.limit l τ M)) :=
  ((iter_limit hl τ M).comp w).congr fun i => (x i).live.covariance.symm

def hessian (C : Schur.Cov M) (v w : Vars M) :=
  ∑ i, v i * ∑ j, w j * (polar C (unit i) (unit j) + polar C (unit j) (unit i))

abbrev HistoryAt.action (x : HistoryAt l τ M) := Mixed.value x.β x.F

lemma HistoryAt.hessian (x : HistoryAt l τ M) (v w : Vars M) :
    D₂ x.action 0 v w = RootGauge.hessian x.C v w := by
  have g (i : AngleSlot M) : D₂ x.action 0 (unit i) w =
      ∑ j, w j * (polar x.C (unit i) (unit j) + polar x.C (unit j) (unit i)) := by
    conv_lhs => rw [← split_inputs w]
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul,smul_eq_mul]
    exact congrArg (w j * ·) (second_form (Inputs.solved x.live) j i)
  conv_lhs => rw [← split_inputs v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,g,RootGauge.hessian]

lemma HistoryAt.second_limit (hl : 2 ≤ l.val) (ht : 0 < τ) {x : ℕ → HistoryAt l τ M}
    (z : Tendsto (fun i => (x i).n) atTop atTop)
    {v w : ℕ → Vars M} {a b : Vars M} (j : Tendsto v atTop (𝓝 a)) (k : Tendsto w atTop (𝓝 b)) :
    Tendsto (fun n => D₂ (x n).action 0 (v n) (w n)) atTop
      (𝓝 (RootGauge.hessian (Schur.Depth.limit l τ M) a b)) := by
  have h (e f : AngleSlot M) : Tendsto (fun n => polar (x n).C (unit e) (unit f))
      atTop (𝓝 (polar (Schur.Depth.limit l τ M) (unit e) (unit f))) := by
    simp only [spike_form,VacuumDensity.scalar]
    split
    · exact ((Complex.continuous_re.tendsto _).comp
        (kernel_limit (fun n => (x n).cov_pos) (fun q i => ht.trans_le (limit_above hl ht q i))
          (to_cov hl z) _ _ _)).div_const _
    exact tendsto_const_nhds
  simp only [HistoryAt.hessian,RootGauge.hessian]
  exact tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp j i).mul
    (tendsto_finsetSum _ fun m _ =>
      (tendsto_pi_nhds.mp k m).mul ((h i m).add (h m i)))

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
