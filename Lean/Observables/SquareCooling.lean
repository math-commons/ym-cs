import ThreePanels

/-!
# Sharp cooling of the probability of unequal thermal draws
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y R S g z t ε : ℝ} {k : ℤ} {P : Period → ℝ}

variable {f : ℝ → ℝ} {X : ℕ → ℝ}

lemma two_cost (a : HeatList f X) (h : 0 < t) :
    u (thermal X t) 2 = (exp (f t) / X 0 ^ t)^2 * miss f t / 2 := by
  have id (W : ℕ → ℝ) : u W 2 = (moments W 1 ^ 2 - moments W 2) / 2 := by
    norm_num [u, coefficient, newton]
    ring
  rw [id,moments_eq a h (by decide : 0 < 1),moments_eq a h (by decide : 0 < 2)]
  push_cast
  rw [one_mul,pow_one,miss_id,div_pow]
  ring

/-- Optimal for a list supported on two states. -/
theorem sharp_cooling (a : HeatList f X) (h : 0 < t) :
    2 * miss f (2*t) * (1 - miss f t)^2 ≤ miss f t ^ 2 := by
  have q := thermal_double a h 2
  rw [two_cost a (by positivity),two_cost a h,miss_id f t,
    two_mul t,Real.rpow_add a.top,← sq,← two_mul t,mul_div_right_comm (exp (f t) ^ 2),← div_pow] at q
  apply le_of_mul_le_mul_left _ (pow_pos (div_pos (exp_pos (f t)) (rpow_pos_of_pos a.top t)) 4)
  linarith only [q]

theorem sharp_loss (a : Trace F) (h : 0 < t) (i : 0 < x) (j : 0 < y) :
    2 * loss F (2*t) x y * (1 - loss F t x y)^2 ≤ loss F t x y ^ 2 :=
  sharp_cooling (a.lists i j).choose_spec h

def stretch (x : ℝ) := 2*x - x^2/2

lemma stretch_mono (p : x ≤ y) (q : y ≤ 1) : stretch x ≤ stretch y := by
  unfold stretch
  nlinarith only [mul_nonneg (sub_nonneg.mpr p) (show 0 ≤ 4-x-y by linarith)]

lemma stretched (a : Trace F) (h : 0 < t) (i : 0 < x) (j : 0 < y) :
    1 - exp (F (2*(2*t)) x y - 4*F t x y) ≤ stretch (loss F t x y) := by
  have e : F (2*(2*t)) x y - 4*F t x y =
      (F (2*(2*t)) x y - 2*F (2*t) x y) + 2*(F (2*t) x y - 2*F t x y) := by ring
  have u : ∀ s, 1-loss F s x y = exp (F (2*s) x y-2*F s x y) := fun s => by
    rw [loss,miss,sub_sub_cancel]
  rw [e,exp_add,two_mul (F (2*t) x y - _),exp_add,← sq,← u,← u]
  unfold stretch
  linarith only [sharp_loss a h i j]

#print axioms two_cost
#print axioms sharp_cooling
#print axioms sharp_loss
#print axioms stretch_mono
#print axioms stretched

end YMCS.Five.Exterior.Slab
