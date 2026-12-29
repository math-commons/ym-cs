import TorusStressLowest
import TorusStressSignal
/-! The exponential rate reads the first distinct energy difference exactly whenever the signal is nonzero. -/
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

def readRate (f : ℝ → ℝ) (t : ℝ) := -log (contrast f t)/t

lemma rate_limit (u : 0 < c) (v : 0 < C)
    (w : ∀ᶠ t : ℝ in atTop, c*exp (-μ*t) ≤ contrast f t ∧ contrast f t ≤ C*exp (-μ*t)) :
    Tendsto (readRate f) atTop (𝓝 μ) := by
  have l (a : ℝ) : Tendsto (fun t : ℝ => μ - log a / t) atTop (𝓝 μ) := by
    have m : Tendsto (fun t : ℝ => log a / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using m.const_sub μ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (l C) (l c) ?_ ?_
  · filter_upwards [w,eventually_gt_atTop (0:ℝ)] with t b r
    have d := log_le_log ((mul_pos u (exp_pos _)).trans_le b.1) b.2
    rw [log_mul v.ne' (exp_pos _).ne',log_exp] at d
    rw [readRate]
    field_simp
    linarith
  filter_upwards [w,eventually_gt_atTop (0:ℝ)] with t b r
  have d := log_le_log (mul_pos u (exp_pos _)) b.1
  rw [log_mul u.ne' (exp_pos _).ne',log_exp] at d
  rw [readRate]
  field_simp
  linarith

theorem Edge.rate (m : Edge X d) (h : HeatList f X) (e : ∃ j, Excited X j) :
    Tendsto (readRate f) atTop (𝓝 (jump X d)) := by
  obtain ⟨c,u,g⟩ := signal_floor h (m.live h e)
  have v := mass_pos h one_pos
  refine rate_limit u (show 0 < heatMass f X 1 ^ 2 * exp (jump X d) by positivity) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t p
  exact ⟨g t p,upper_contrast h (m.bound h) p⟩

theorem nonzero_rate (h : HeatList f X) (p : 0 < t) (m : 0 < contrast f t) :
    ∃ d, Edge X d ∧ Excited X d ∧ 0 < jump X d ∧ Beyond X (jump X d) ∧
      Tendsto (readRate f) atTop (𝓝 (jump X d)) := by
  obtain ⟨d,b⟩ := edge_exists h
  have e := (signal_iff h p).mp m
  exact ⟨d,b,b.live h e,jump_pos (b.live h e),b.bound h,b.rate h e⟩

end YMCS.Marked.Stress
end
