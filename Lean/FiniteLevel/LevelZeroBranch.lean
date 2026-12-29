import LevelZeroMaps
/-!
# Analytic branch on a zero-free disk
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
namespace ZeroFree
open Metric
variable {R B D a c : ℝ} {F T : ℂ → ℂ} {z w : ℂ}
lemma branch_at (hc : ContinuousAt F z)
    (d : DifferentiableAt ℂ (fun y => Complex.exp (F y)) z) : DifferentiableAt ℂ F z := by
  have p : Complex.exp (F z) ≠ 0 := Complex.exp_ne_zero _
  have dr := d.div_const (Complex.exp (F z))
  have h : Complex.exp (F z) / Complex.exp (F z) ∈ Complex.slitPlane := by
    rw [div_self p]
    exact Complex.one_mem_slitPlane
  have q := ((Complex.differentiableAt_log h).comp z dr).add_const (F z)
  refine q.congr_of_eventuallyEq ?_
  have low : Tendsto (fun y => (F y - F z).im) (𝓝 z) (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_im.continuousAt.tendsto.comp (hc.sub_const (F z)))
  filter_upwards [low.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)]
    with y hy
  simp only [Function.comp_apply,← Complex.exp_sub,Complex.log_exp hy.1 hy.2.le,sub_add_cancel]

theorem branch (hR : 0 < R) (d : DifferentiableOn ℂ T (ball 0 R))
    (nz : ∀ z ∈ ball (0:ℂ) R, T z ≠ 0) :
    ∃ F, DifferentiableOn ℂ F (ball 0 R) ∧ ∀ z ∈ ball (0:ℂ) R, Complex.exp (F z) = T z := by
  haveI : ContractibleSpace (ball (0:ℂ) R) := Metric.contractibleSpace_ball hR
  obtain ⟨F,hf,q⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (show IsSimplyConnected (ball (0:ℂ) R) from inferInstanceAs (SimplyConnectedSpace _))
    isOpen_ball d.continuousOn (by rintro ⟨z,hz,e⟩; exact nz z hz e)
  have e : DifferentiableOn ℂ (fun z => Complex.exp (F z)) (ball 0 R) := d.congr q
  refine ⟨F,?_,fun _ hx => q hx⟩
  intro z hz
  have hm := isOpen_ball.mem_nhds hz
  exact (branch_at (hf.continuousAt hm) (e.differentiableAt hm)).differentiableWithinAt

#print axioms branch

end ZeroFree

end YMCS.Level.PureGuard
