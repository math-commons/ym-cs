import TorusStressPair
/-! Only a strict change in energy is an excitation. A repeated lowest energy is harmless. -/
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

def jump (X : ℕ → ℝ) (j : ℕ) :=
  Torus.ShortTrace.energy X j - Torus.ShortTrace.energy X 0

def Excited (X : ℕ → ℝ) (j : ℕ) : Prop := 0 < X j ∧ X j < X 0

def Beyond (X : ℕ → ℝ) (μ : ℝ) : Prop := ∀ j, Excited X j → μ ≤ jump X j

lemma unit_lt (h : HeatList f X) (e : Excited X j) : unitWeight X j < 1 :=
  (div_lt_one h.top).mpr e.2

lemma jump_pos (e : Excited X j) : 0 < jump X j := by
  unfold jump Torus.ShortTrace.energy
  linarith [Real.log_lt_log e.1 e.2]

lemma unit_exp (h : HeatList f X) (b : 0 < X j) (t : ℝ) :
    (unitWeight X j)^t = exp (-jump X j * t) := by
  rw [← normalized h,show -jump X j * t = -t * jump X j by ring]
  rw [jump,mul_sub,exp_sub,heat_term b,heat_term h.top,Five.Exterior.thermal]

theorem lower_contrast (h : HeatList f X) (e : Excited X j) (p : 1 ≤ t) :
    ((1-unitWeight X j)^2/(4*heatMass f X 1)) * exp (-jump X j * t) ≤ contrast f t := by
  have r := zero_lt_one.trans_le p
  have m := mass_pos h one_pos
  have n := mass_pos h r
  have u := mass_decrease h r (show t ≤ t+1 by linarith)
  have v := mass_decrease h one_pos p
  have k := (pow_le_pow_left₀ (mass_pos h (show 0 < t+1 by linarith)).le u 2).trans
    (show heatMass f X t ^ 2 ≤ heatMass f X t * heatMass f X 1 by
      rw [sq]; exact mul_le_mul_of_nonneg_left v n.le)
  have q := mul_le_mul_of_nonneg_left k (contrast_nonneg h r)
  rw [centered h r] at q
  have z : dispersion f X t (bary f X t) ≤ contrast f t * heatMass f X 1 := by
    rw [mul_left_comm] at q
    exact le_of_mul_le_mul_left q n
  rw [← unit_exp h e.1,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm]
  linear_combination spread_floor h r j (bary f X t) + 4*z

end YMCS.Marked.Stress
end
