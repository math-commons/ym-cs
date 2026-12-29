import TorusStressMultiplicity
/-! A two-time rank ceiling forces a gap after the ground block. Each excitation obeys the same estimate. -/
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

lemma Edge.excited_lower (m : Edge X d) (h : HeatList f X) (e : Excited X j) (p : 0 < t) :
    (d:ℝ) + exp (-jump X j*t) ≤ effective f t := by
  have b := div_le_div_of_nonneg_right (h.2.1 (m.minimal e)) h.top.le
  rw [← unit_exp h e.1]
  exact (add_le_add_right (rpow_le_rpow (unit_bounds h j).1 b p.le) _).trans
    ((m.floor h p).trans (effective_ge h p))

theorem Edge.window (m : Edge X d) (h : HeatList f X) (p : 0 < t)
    (c : effective f t ≤ d + (1:ℝ)/2) : Beyond X (log 2/t) := by
  intro j e
  have v := m.excited_lower h e p
  have r := log_le_log (exp_pos (-jump X j*t))
    (show exp (-jump X j*t) ≤ (1:ℝ)/2 by linarith)
  rw [log_exp,log_div one_ne_zero (by norm_num),log_one] at r
  rw [div_le_iff₀ p]
  linarith

lemma Edge.tail_bound (m : Edge X d) (h : HeatList f X) (v : Beyond X μ) (p : 1 < t) :
    heatMass f X t ≤ (d:ℝ) + exp (-μ*(t-1))*effective f 1 := by
  rw [m.split h (zero_lt_one.trans p)]
  have a := relative_list h
  have b : unitWeight X d ^ (t-1) ≤ exp (-μ*(t-1)) := by
    rcases (h.1 d).eq_or_lt with e|e
    · rw [unitWeight,← e,zero_div,zero_rpow (sub_pos.mpr p).ne']
      exact (exp_pos _).le
    rw [unit_exp h e]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (v d ⟨e,m.2.1⟩))
      (sub_nonneg.mpr p.le))
  have w := effective_ge h one_pos
  rw [m.split h one_pos] at w
  exact add_le_add_right ((a.rest_upper d p.le).trans
    (mul_le_mul b (by linarith [Nat.cast_nonneg (α:=ℝ) d]) (rest_nn a _ _) (exp_pos _).le)) _

end YMCS.Marked.Stress
end
