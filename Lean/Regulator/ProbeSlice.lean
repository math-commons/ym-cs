import ProbePadding
/-! Differentiate a scalar extension in one coordinate and set that
coordinate to zero. The real agreement set needs no common radius. -/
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

open Metric
variable {p : ℕ} {ρ K : ℝ}

def along (x : Fin p → ℝ) (s : ℝ) := pad ℝ p x + s • pulse 0

lemma along_zero (x : Fin p → ℝ) : along x 0 = pad ℝ p x := by simp [along]

lemma along_deriv (x : Fin p → ℝ) : HasDerivAt (along x) (pulse 0) 0 := by
  unfold along
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (pulse (0 : Fin (p+1)))).const_add
    (pad ℝ p x))

theorem differentiate {f : (Fin (p+1) → ℝ) → ℝ} {g : (Fin p → ℝ) → ℝ}
    (hr : 0 < ρ) (h : Extension ρ K f)
    (d : ∀ᶠ x in 𝓝 0, HasDerivAt (f ∘ along x) (g x) 0) :
    Extension (ρ/2) (2*K/(ρ/2)) g := by
  obtain ⟨H,a,b,c⟩ := h
  let v := realAxes (p+1) (pulse 0)
  let E := ContinuousLinearMap.apply ℂ ℂ v
  have inc {z : Fin p → ℂ} (hz : z ∈ ball 0 (ρ/2)) :
      ball (pad ℂ p z) (ρ/2) ⊆ ball 0 ρ := by
    intro y hy
    rw [mem_ball] at hz hy ⊢
    rw [dist_zero_right] at hz
    have g := dist_triangle y (pad ℂ p z) 0
    rw [dist_zero_right (pad ℂ p z)] at g
    linarith only [g,pad_norm z,hz,hy]
  have self {z : Fin p → ℂ} (hz : z ∈ ball 0 (ρ/2)) :=
    inc hz (mem_ball_self (half_pos hr))
  refine ⟨fun z => fderiv ℂ H (pad ℂ p z) v,?_,?_,?_⟩
  · intro z hz
    exact (E.analyticAt _).comp ((a.fderiv _ (self hz)).comp ((pad ℂ p).analyticAt z))
  · intro z hz
    have u : ‖fderiv ℂ H (pad ℂ p z)‖ ≤ 2*K/(ρ/2) := by
      apply Complex.norm_fderiv_le_div_of_mapsTo_ball _ _ (half_pos hr)
      · exact fun y hy => (a y (inc hz hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [mem_closedBall,dist_eq_norm]
        exact (norm_sub_le _ _).trans ((add_le_add (b _ (inc hz hy)) (b _ (self hz))).trans_eq
          (two_mul _).symm)
    refine ((fderiv ℂ H (pad ℂ p z)).le_opNorm v).trans ?_
    rw [show ‖v‖ = 1 from realPulse _,mul_one]; exact u
  have re : Tendsto (realAxes p) (𝓝 0) (𝓝 0) := by simpa using (realAxes p).continuous.tendsto 0
  have t : Tendsto (pad ℝ p) (𝓝 0) (𝓝 0) := by simpa using (pad ℝ p).continuous.tendsto 0
  filter_upwards [d,re.eventually (ball_mem_nhds _ (half_pos hr)),t.eventually c.eventually_nhds]
    with x dx hx cx
  have r : realAxes (p+1) (along x 0) = pad ℂ p (realAxes p x) := by rw [along_zero,pad_real]
  have hh := (a _ (self hx)).differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [← r] at hh
  have q := hh.comp_hasDerivAt 0 ((realAxes (p+1)).hasFDerivAt.comp_hasDerivAt 0 (along_deriv x))
  have z : Tendsto (along x) (𝓝 0) (𝓝 (pad ℝ p x)) := by
    rw [← along_zero]; exact (along_deriv x).continuousAt.tendsto
  change (↑(g x) : ℂ) = fderiv ℂ H (pad ℂ p (realAxes p x)) v
  rw [← r]
  apply dx.ofReal_comp.unique
  exact q.congr_of_eventuallyEq (z.eventually cx)

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
