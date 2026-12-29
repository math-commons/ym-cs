import DepthGreen

/-! The second derivative of the stationary graph. Convergence of the
incoming cubic tensor is sufficient on a fixed fine shape. -/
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

def joint3 (l : ℕ+) (τ : ℝ) (U : Tensor (fine l M) 2) (a b c : JointPoint l M) :=
  (l.val:ℝ) * tri U (fineInput l M a) (fineInput l M b) (fineInput l M c) +
    τ⁻¹ * mismatch3 a b c

variable {x : ℕ → Transition l τ M} {U : Tensor (fine l M) 2}

lemma joint3_limit (u : Arrives (fun i => (x i).old) U)
    {a b c : ℕ → JointPoint l M} {a' b' c' : JointPoint l M}
    (f : Tendsto a atTop (𝓝 a')) (g : Tendsto b atTop (𝓝 b')) (h : Tendsto c atTop (𝓝 c')) :
    Tendsto (fun i => D₃ (x i).sel.jointEnergy 0 (a i) (b i) (c i)) atTop
      (𝓝 (joint3 l τ U a' b' c')) := by
  have m : Tendsto (fun i => mismatch3 (a i) (b i) (c i)) atTop (𝓝 (mismatch3 a' b' c')) := by
    unfold mismatch3
    refine tendsto_finsetSum _ fun e _ => ?_
    exact app_limit (app_limit (app_limit (tendsto_const_nhds
      (x := D₃ (Susceptibility.cost l e) 0)) f) g) h
  have p := tri_limit u.2 (((fineInput l M).continuous.tendsto _).comp f)
    (((fineInput l M).continuous.tendsto _).comp g) (((fineInput l M).continuous.tendsto _).comp h)
  refine ((p.const_mul (l.val:ℝ)).add (m.const_mul τ⁻¹)).congr fun i => ?_
  rw [split_three]
  simp only [Function.comp_apply]
  rw [← (x i).old.third]
  rfl

def limitBend (l : ℕ+) (τ : ℝ) (U : Tensor (fine l M) 2)
    (a b : AngleSlot M) : JointPoint l M :=
  (0, WithLp.toLp 2 (Slice.wave (fun i =>
    ∑ j : Slot l M, limitGreen l τ M i j *
      -joint3 l τ U (limitCol l τ a) (limitCol l τ b) (highPulse j))))

def Transition.curve (s : Transition l τ M) (a b : AngleSlot M) :=
  bend s.B (unit a) (unit b)

theorem curve_limit (hl : 2 ≤ l.val) (ht : 0 < τ)
    (u : Arrives (fun i => (x i).old) U) (a b : AngleSlot M) :
    Tendsto (fun n => (x n).curve a b) atTop (𝓝 (limitBend l τ U a b)) := by
  have z := col_limit (x := x) hl ht u.1
  have g := green_limit (x := x) hl ht u.1
  have h (i : Slot l M) : Tendsto (fun n => ((x n).curve a b).2 i.1 i.2) atTop
      (𝓝 ((limitBend l τ U a b).2 i.1 i.2)) := by
    refine (tendsto_finsetSum (univ : Finset (Slot l M)) fun j _ =>
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp g i) j).mul
        (joint3_limit (x := x) u (z a) (z b) (tendsto_const_nhds (x := highPulse j))).neg).congr ?_
    exact fun n => (read_bend (x n).B (Inputs.solved (x n).old.live) ht (unit a) (unit b) i).symm
  have f : Tendsto (fun n => ((x n).curve a b).1) atTop (𝓝 ((limitBend l τ U a b).1)) :=
    (tendsto_const_nhds (x := (0:Space M))).congr
      fun n => (vertical_bend (x n).B (Inputs.solved (x n).old.live) ht (unit a) (unit b)).symm
  have t : Tendsto (fun n => ((x n).curve a b).2) atTop (𝓝 ((limitBend l τ U a b).2)) := by
    have v (i : Free l M) : Tendsto (fun n => ((x n).curve a b).2 i) atTop
        (𝓝 ((limitBend l τ U a b).2 i)) :=
      ((PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).tendsto _).comp
        (tendsto_pi_nhds.mpr fun j => h (i,j))
    exact ((PiLp.continuous_toLp 2 (fun _ : Free l M => Colour.Triple)).tendsto _).comp
      (tendsto_pi_nhds.mpr v)
  exact f.prodMk_nhds t

end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
