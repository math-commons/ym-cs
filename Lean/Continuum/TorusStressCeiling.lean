import TorusStressRankWindow
/-! A uniform first separation makes the effective rank approximate a locally bounded integer. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}

lemma Edge.ceiling (m : Edge X d) (h : HeatList f X) (v : Beyond X μ)
    (p : 1 < t) (q : exp (-μ*(t-1))*effective f 1 ≤ 1/8) :
    effective f t < (d:ℝ) + 1/2 := by
  have r : 0 < t := zero_lt_one.trans p
  have a : (1:ℝ) ≤ d := by exact_mod_cast m.1
  have b := m.tail_bound h v p
  have c : heatMass f X t ≤ (d:ℝ) + 1/8 := by linarith
  have z := pow_le_pow_left₀ (mass_pos h r).le c 2
  rw [effective_eq h,div_lt_iff₀ (mass_pos h (by positivity))]
  nlinarith only [z,a,mul_le_mul_of_nonneg_left
    (m.mass_lower h (show 0 < 2*t by positivity))
      (show 0 ≤ (d:ℝ)+1/2 by positivity)]

lemma choose_late (a : 0 < μ) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, 1 < t ∧ exp (-μ*(t-1))*C ≤ 1/8 := by
  have e : Tendsto (fun t : ℝ => t-1) atTop atTop :=
    tendsto_atTop.mpr fun r => (eventually_ge_atTop (r+1)).mono fun _ c => by linarith
  have v := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (e.const_mul_atTop a))
  have b := v.mul_const C
  rw [zero_mul] at b
  filter_upwards [eventually_gt_atTop (1:ℝ),b.eventually
    (gt_mem_nhds (show (0:ℝ)<1/8 by norm_num))] with t p q
  exact ⟨p,by rw [neg_mul]; exact q.le⟩

end YMCS.Marked.Stress
end
