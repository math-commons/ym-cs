import TorusStressSparse
/-! A single strict inequality detects a genuinely different scalar energy. Multiple ground states alone never produce a signal. -/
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

lemma spread_zero (h : HeatList f X) (p : 0 < t) (v : ¬∃ j, Excited X j) :
    dispersion f X t 1 = 0 := by
  have a (i : ℕ) : spread X t 1 i = 0 := by
    rcases (h.1 i).eq_or_lt with r|r
    · simp [spread,unitWeight,← r,zero_rpow p.ne']
    have y : X i = X 0 := le_antisymm (h.2.1 (Nat.zero_le i))
      (le_of_not_gt fun b => v ⟨i,r,b⟩)
    simp [spread,unitWeight,y,h.top.ne']
  rw [← (spread_identity h p 1).tsum_eq]
  simp [a]

theorem signal_iff (h : HeatList f X) (p : 0 < t) :
    0 < contrast f t ↔ ∃ j, Excited X j := by
  constructor
  · intro d
    by_contra v
    have e := upper_dispersion h p
    rw [spread_zero h p v,mul_zero] at e
    exact d.not_ge e
  rintro ⟨j,e⟩
  have i := sub_pos.mpr (unit_lt h e)
  have m := rpow_pos_of_pos (show 0 < unitWeight X j from div_pos e.1 h.top) t
  have v := spread_floor h p j (bary f X t)
  have g : 0 < dispersion f X t (bary f X t) := by
    linarith only [v,mul_pos m (pow_pos i 2)]
  have y := mul_pos (mass_pos h p) g
  rw [← centered h p] at y
  exact pos_of_mul_pos_left y (sq_nonneg _)

theorem no_signal (h : HeatList f X) (p : 0 < t) (m : contrast f t = 0) :
    ∀ u, 0 < u → contrast f u = 0 := by
  intro u r
  exact le_antisymm (le_of_not_gt fun a =>
    ((signal_iff h p).mpr ((signal_iff h r).mp a)).ne' m) (contrast_nonneg h r)

end YMCS.Marked.Stress
end
