import FourthMoment

/-!
# An odds estimate for cooling by four thirds
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Fourth
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l d : ℕ} {S : ℝ}
variable {a b c e u₀ v₀ : ℝ}

lemma masses (h : HeatList f X) (p : 0 < t) :
    2 * exp (f (4*t/3))^6 * miss f (4*t/3)^3 ≤ exp (f t)^8 * miss f t ^4 := by
  have a := cooling h p 2
  rw [two_cost h (by positivity),two_cost h p] at a
  have d := rpow_pos_of_pos h.top (4*t/3)
  have e := rpow_pos_of_pos h.top t
  have j : (X 0 ^ (4*t/3))^6 = (X 0 ^ t)^8 := by
    rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (h.1 _),← Real.rpow_mul (h.1 _)]
    push_cast
    ring_nf
  field_simp at a
  rw [j] at a
  apply le_of_mul_le_mul_right _ (pow_pos e 8)
  linarith only [a]

lemma odds (h : HeatList f X) (p : 0 < t) (e : 0 ≤ 1-stretch (miss f t))
    (q : 0 ≤ miss f (4*t/3)) :
    2 * (miss f (4*t/3) * (1-stretch (miss f t)))^3 ≤
      (1 - miss f (4*t/3))^3 * miss f t ^4 := by
  have i := masses h p
  have a := expand h p
  rw [show 8*t/3 = 2*(4*t/3) by ring,miss_id] at a
  have b := pow_le_pow_left₀ (mul_nonneg (exp_pos _).le e) a 3
  rw [mul_pow,← exp_nat_mul,show (↑(3:ℕ):ℝ)*(8*f t/3) = 8*f t by push_cast;ring,
    show exp (8*f t) = exp (f t)^8 by simpa using exp_nat_mul (f t) 8] at b
  have z : 0 ≤ 1 - miss f (4*t/3) := by rw [miss,sub_sub_cancel];positivity
  apply le_of_mul_le_mul_left _ (pow_pos (exp_pos (f t)) 8)
  linarith only [mul_le_mul_of_nonneg_right b (pow_nonneg q 3),
    mul_le_mul_of_nonneg_right i (pow_nonneg z 3)]

#print axioms masses
#print axioms odds

end YMCS.Five.Exterior.Slab.Fourth
