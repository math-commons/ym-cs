import TiltAction
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

open MeasureTheory Gibbs
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {S : Set X}
    {P : X → ℂ} {H : ℂ → ℂ} {B : ℝ}

lemma real_axis (win : Window ν S) (p : Continuous P)
    (a : ∀ z, ‖z‖ ≤ 4 → exp (H z) = ∫ x, exp (rotate z (P x)) ∂ν)
    {w : ℝ} (h : |w| ≤ 4) :
    exp (H w) = exp (((H w).re:ℂ)) ∧ (H w).re = Real.log (part ν (along w P)) := by
  have y : exp (H w) = (part ν (along w P) : ℂ) := by
    rw [a w (by simpa using h),part,← integral_complex_ofReal]
    simp only [rotate_real,Complex.ofReal_exp,along]
  have e := congrArg norm y
  rw [norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (win.pos (along_cont w p))] at e
  exact ⟨by rw [← ofReal_exp,e,y],by rw [← e,Real.log_exp]⟩

def slip (H : ℂ → ℂ) (w : ℝ) := H w - ((H w).re:ℂ)

lemma stable (win : Window ν S) (p : Continuous P)
    (a : ∀ z, ‖z‖ ≤ 4 → exp (H z) = ∫ x, exp (rotate z (P x)) ∂ν)
    (q : DifferentiableOn ℂ H (closedBall 0 4)) :
    (∀ w, |w| ≤ 4 → slip H w = slip H 0) ∧ exp (slip H 0) = 1 := by
  let T : Set ℝ := Set.Icc (-4) 4
  have h (w : ℝ) (hw : w ∈ T) : exp (slip H w) = 1 := by
    rw [slip,exp_sub,(real_axis win p a (abs_le.mpr hw)).1,div_self (exp_ne_zero _)]
  have m : (0 : ℝ) ∈ T := by norm_num [T]
  refine ⟨?_,h 0 m⟩
  have y : ContinuousOn (fun w : ℝ => H w) T :=
    q.continuousOn.comp continuous_ofReal.continuousOn (fun x e => by
      simpa [mem_closedBall] using (abs_le.mpr e))
  have u : ContinuousOn (slip H) T :=
    y.sub (continuous_ofReal.comp_continuousOn (continuous_re.comp_continuousOn y))
  have z := lift_small isPreconnected_Icc (u.sub continuousOn_const) m
    (sub_self _) zero_lt_one (fun x e => ⟨0,norm_zero.le, by rw [Pi.sub_apply,exp_sub,h x e,h 0 m,
      exp_zero,div_one]⟩)
  intro w hw
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (z w (abs_le.mp hw)))


/-- Use a single additive constant on the disk to choose the actual
real log on the diameter. -/
theorem bind (win : Window ν S) (p : Continuous P)
    (a : ∀ z, ‖z‖ ≤ 4 → exp (H z) = ∫ x, exp (rotate z (P x)) ∂ν)
    (q : DifferentiableOn ℂ H (closedBall 0 4)) (t : ∀ z, ‖z‖ ≤ 4 → ‖H z‖ ≤ B) :
    LogDisk ν P (fun z => H z - slip H 0) (3*B) := by
  obtain ⟨y,k⟩ := stable win p a q
  refine ⟨p,q.sub_const _,?_,?_,?_⟩
  · intro z hz
    have g := t (0:ℝ) (by norm_num)
    apply (norm_sub_le ..).trans
    have m := norm_sub_le (H (0:ℝ)) (((H (0:ℝ)).re):ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs] at m
    unfold slip
    linarith only [m,abs_re_le_norm (H (0:ℝ)),g,t z hz]
  · intro w hw
    rw [← y w hw,slip,sub_sub_cancel,(real_axis win p a hw).2]
  · rw [exp_sub,k,div_one,a I (by norm_num)]
    simp_rw [rotate_I]

end TiltDisk
end YMCS.SignedCover
end
