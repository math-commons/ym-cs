import FoldInput
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.Vacuum.Forest.Fold
open Slice Comparison YMCS.LatticePaths YMCS.Torus.Vacuum.Germ Prediction
open ScoreRows.Propagation.Assembly.Moving
open YMCS.Ward YMCS.Ward.Path YMCS.Ward.Link
open YMCS.AbsoluteComposition YMCS.AbsoluteSeries YMCS.SpatialCost
open YMCS.Degrees YMCS.SeriesGradient
open Slice.Continuation
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε t b ρ L : ℝ}
variable {x y : Site M} {g : Frames M} {μ C : ℝ}

def logAngles (ρ : ℝ) (V : Field M) := coordinates ρ (Angular.angle ∘ V)
def sample (p : Data M) : Frames M × Field M :=
  (Angular.put ∘ p.1,Angular.put ∘ p.2)

lemma log_near (h : 0 < ρ) :
    ∀ᶠ V : Field M in 𝓝 1, logAngles ρ V = Link.angular ρ V := by
  filter_upwards [angle_near_field (M := M) h] with V c
  funext j
  have v : ρ * Link.angular ρ V j = Angular.angle (V j.1) j.2 := congrFun (c j.1) j.2
  exact (div_eq_iff h.ne').mpr (v.symm.trans (mul_comm _ _))

lemma sample_near : Tendsto (sample (M := M)) (𝓝 0) (𝓝 (1,1)) := by
  have a : Tendsto (fun p : Data M => p.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have b : Tendsto (fun p : Data M => p.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  exact (tendsto_pi_nhds.mpr fun i => Angular.put_limit.comp
    (tendsto_pi_nhds.mp a i)).prodMk_nhds (tendsto_pi_nhds.mpr fun i =>
      Angular.put_limit.comp (tendsto_pi_nhds.mp b i))

lemma gauge_seed {F : Series (Letter M)} (h : 0 < ρ) (a : Gauge F ρ) :
    ∀ᶠ p : Data M in 𝓝 0, evaluateReal F (leftSide ρ p) = evaluateReal F (rightSide ρ p) := by
  have c : Continuous (fun x : Frames M × Field M => rotate x.1 x.2) := by
    unfold rotate
    fun_prop
  have t := c.tendsto (1,1)
  have e : rotate (1:Frames M) 1 = 1 := by ext; simp [rotate]
  rw [e] at t
  have r : ∀ᶠ p : Data M in 𝓝 0, ∀ i, Angular.angle (Angular.put (p.2 i)) = p.2 i :=
    eventually_all.mpr fun i => (tendsto_pi_nhds.mp (continuous_snd.tendsto (0:Data M)) i).eventually
      undo_entry
  filter_upwards [r,sample_near.eventually (a 1),
    (t.comp sample_near).eventually (log_near h),
    ((continuous_snd.tendsto _).comp sample_near).eventually (log_near h)]
    with p w g k j
  change evaluateReal F (Link.angular ρ (rotate (sample p).1 (sample p).2)) =
    evaluateReal F (Link.angular ρ (sample p).2) at g
  have y : logAngles ρ (sample p).2 = rightSide ρ p := by
    funext i
    simp only [logAngles,sample,coordinates,Function.comp_apply,w,rightSide]
  change logAngles ρ (sample p).2 = Link.angular ρ (sample p).2 at j
  rw [← j,y] at g
  exact (congrArg (evaluateReal F) k).trans g

/-- Analytic continuation on the product of the frame and link balls.
The radius only uses the one-link translation. -/
theorem gauge_ball {F : Series (Letter M)} (h : 0 < ρ) (d : 0 < δ)
    (u : δ ≤ ρ) (a : SpinRadius ρ δ) (f : Gauge F ρ) {p : Data M} (m : ‖p‖ < δ) :
    evaluateReal F (leftSide ρ p) = evaluateReal F (rightSide ρ p) := by
  refine continue_real (u := evaluateReal F ∘ leftSide ρ) (v := evaluateReal F ∘ rightSide ρ)
    d (fun p b => ?_) (fun p b => ?_) (gauge_seed h f) m
  · obtain ⟨t,_,k,_⟩ := regular_sides h u a p b
    exact (analytic_eval F k).comp _ t
  · obtain ⟨_,t,_,k⟩ := regular_sides h u a p b
    exact (analytic_eval F k).comp _ t

end
end YMCS.Torus.Vacuum.Forest.Fold
