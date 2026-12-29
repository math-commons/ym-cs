import TorusStressSpread
import TorusStressContrast
/-! The determinant centers the spread at its mean and bounds it above at the ground value. -/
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

lemma centered (h : HeatList f X) (p : 0 < t) :
    contrast f t * heatMass f X (t+1)^2 =
      heatMass f X t * dispersion f X t (bary f X t) := by
  have a := mass_pos h p
  rw [contrast_id h,dispersion,bary]
  field_simp
  ring

theorem contrast_nonneg (h : HeatList f X) (p : 0 < t) : 0 ≤ contrast f t := by
  have q : 0 < heatMass f X (t+1) := mass_pos h (by linarith)
  apply nonneg_of_mul_nonneg_left _ (pow_pos q 2)
  rw [centered h p]
  exact mul_nonneg (mass_pos h p).le (dispersion_nonneg h p _)

lemma upper_dispersion (h : HeatList f X) (p : 0 < t) :
    contrast f t ≤ heatMass f X t * dispersion f X t 1 := by
  have r := one_le_pow₀ (mass_ge h (show 0 < t+1 by linarith)) (n:=2)
  refine (le_mul_of_one_le_right (contrast_nonneg h p) r).trans ?_
  rw [contrast_id h,dispersion]
  nlinarith only [sq_nonneg (heatMass f X t - heatMass f X (t+1))]

lemma spread_floor (h : HeatList f X) (p : 0 < t) (j : ℕ) (c : ℝ) :
    unitWeight X j ^ t * (1 - unitWeight X j)^2 ≤ 4 * dispersion f X t c := by
  have a := spread_le h p c 0
  have b := spread_le h p c j
  rw [spread,unit_top h,one_rpow,one_mul] at a
  rw [spread] at b
  have n := rpow_nonneg (unit_bounds h j).1 t
  have r := Real.rpow_le_one (unit_bounds h j).1 (unit_bounds h j).2 p.le
  have z := (mul_le_of_le_one_left (sq_nonneg (1-c)) r).trans a
  have e := mul_nonneg n (sq_nonneg (1+unitWeight X j-2*c))
  linear_combination 2*z + 2*b + e

end YMCS.Marked.Stress
end
