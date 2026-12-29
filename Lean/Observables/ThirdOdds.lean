import ThirdTriple

/-!
# An odds bound after the shorter cooling step
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Third
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l d : ℕ} {S : ℝ}
variable {a b c e u₀ v₀ : ℝ}

lemma masses (h : HeatList f X) (p : 0 < t) :
    2 * exp (f (3*t/2))^4 * miss f (3*t/2)^2 ≤ exp (f t)^6 * miss f t ^3 := by
  have a := cooling h p 2
  rw [two_cost h (by positivity),two_cost h p] at a
  have d := rpow_pos_of_pos h.top (3*t/2)
  have e := rpow_pos_of_pos h.top t
  have j : (X 0 ^ (3*t/2))^4 = (X 0 ^ t)^6 := by
    rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (h.1 _),← Real.rpow_mul (h.1 _)]
    push_cast
    ring_nf
  field_simp at a
  rw [j] at a
  apply le_of_mul_le_mul_right _ (pow_pos e 6)
  linarith only [a]

lemma odds (h : HeatList f X) (p : 0 < t) (e : 0 ≤ 1 - 3/2*miss f t) :
    2 * (miss f (3*t/2) * (1 - 3/2*miss f t))^2 ≤
      (1 - miss f (3*t/2))^2 * miss f t ^3 := by
  have i := masses h p
  have a := triple h p
  rw [show 3*t = 2*(3*t/2) by ring,miss_id] at a
  have b := pow_le_pow_left₀ (mul_nonneg (by positivity) e) a 2
  apply le_of_mul_le_mul_left _ (pow_pos (exp_pos (f t)) 6)
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (miss f (3*t/2))),
    mul_le_mul_of_nonneg_right i (sq_nonneg (1-miss f (3*t/2)))]

#print axioms masses
#print axioms odds

end YMCS.Five.Exterior.Slab.Third
