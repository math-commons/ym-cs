import DepthCubic
import DepthInverse
import StationaryBend

/-! Convergence of the inverse of the actual vertical Hessian.
The bound is the existing single-history inverse estimate. -/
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

def joint2 (l : ℕ+) (τ : ℝ) (a b : JointPoint l M) :=
  (l.val:ℝ) * hessian (Schur.Depth.limit l τ (fine l M)) (fineInput l M a) (fineInput l M b) +
    τ⁻¹ * ∑ e : Site M × Axis, D₂ (Susceptibility.cost l e) 0 a b

def Transition.high (s : Transition l τ M) (i j : Slot l M) :=
  D₂ s.sel.jointEnergy 0 (highPulse j) (highPulse i)

def limitHigh (l : ℕ+) (τ : ℝ) (M : Shape) (i j : Slot l M) :=
  joint2 l τ (highPulse j) (highPulse i)

def Transition.green (s : Transition l τ M) (i j : Slot l M) := inverseEntry s.B i j 0

def limitGreen (l : ℕ+) (τ : ℝ) (M : Shape) (i j : Slot l M) :=
  (Matrix.of (limitHigh l τ M))⁻¹ i j

lemma Transition.entry_high (s : Transition l τ M) (i j : Slot l M) :
    highOp s.B 0 (Slice.pulse j.1 j.2) i.1 i.2 = s.high i j := by
  rw [← test_axis (highOp s.B 0 (Slice.pulse j.1 j.2)) i,highOp,station_zero]
  change inner ℝ (D₁ (Reduced.gradient (energy l M s.old.β τ s.old.F)) 0
    (0,Slice.pulse j.1 j.2)) _ = _
  rw [inner_eq (regular_energy (Inputs.solved s.old.live))]
  rfl

lemma Transition.inverse (s : Transition l τ M) (ht : 0 < τ) :
    YMCS.Depth.Left s.high s.green := by
  intro i j
  have q : susceptibility s.B 0 (highOp s.B 0 (Slice.pulse j.1 j.2)) = Slice.pulse j.1 j.2 :=
    solve_of_unit (nonsingular_zero s.B (Inputs.solved s.old.live) ht) rfl
  have h := apply_op i (susceptibility s.B 0).toLinearMap (highOp s.B 0 (Slice.pulse j.1 j.2))
  change susceptibility s.B 0 (highOp s.B 0 (Slice.pulse j.1 j.2)) i.1 i.2 = _ at h
  simp_rw [q,s.entry_high] at h
  apply h.symm.trans
  obtain ⟨e,c⟩ := i
  obtain ⟨d,k⟩ := j
  by_cases r : e = d <;> by_cases u : c = k <;> simp [Slice.pulse,unitAxis,r,u,Ne.symm]

lemma Transition.split2 (s : Transition l τ M) (a b : JointPoint l M) :
    D₂ s.sel.jointEnergy 0 a b = (l.val:ℝ) * D₂ s.old.action 0 (fineInput l M a) (fineInput l M b) +
      τ⁻¹ * ∑ e : Site M × Axis, D₂ (Susceptibility.cost l e) 0 a b := by
  have h := energy_derivative (Inputs.solved s.old.live) (p := 2) ![a,b]
  simp only [iteratedFDeriv_succ_apply_right] at h
  exact h

variable {x : ℕ → Transition l τ M}

lemma high_limit (hl : 2 ≤ l.val) (ht : 0 < τ)
    (g : Tendsto (fun i => (x i).old.n) atTop atTop) :
    Tendsto (fun i => (x i).high) atTop (𝓝 (limitHigh l τ M)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [Transition.high,Transition.split2]
  exact ((HistoryAt.second_limit (x := fun n => (x n).old) hl ht g tendsto_const_nhds
    tendsto_const_nhds).const_mul _).add_const _

theorem green_limit (hl : 2 ≤ l.val) (ht : 0 < τ)
    (g : Tendsto (fun i => (x i).old.n) atTop atTop) :
    Tendsto (fun i => (x i).green) atTop (𝓝 (limitGreen l τ M)) := by
  obtain ⟨d,K,h,k,t⟩ := common_inverse l ht
  apply YMCS.Depth.inverse_limit (high_limit (x := x) hl ht g) (fun i => (x i).inverse ht) k
  intro n i j
  refine (inverse_zero (x n).B (Inputs.solved (x n).old.live) ht t i j).trans ?_
  exact mul_le_of_le_one_right k
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.le) dist_nonneg))

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
