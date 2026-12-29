import FourthLine

/-!
# Nonnegative elementary coefficients bound the combination of two moments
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

def stretch (x : ℝ) := 4/3*x + x^2/6

lemma fourth_id (w : ℕ → ℝ) :
    4*moments w 1*moments w 3 - moments w 4 =
      -(3/2)*moments w 1 ^ 4 + 5*moments w 1 ^ 2*moments w 2 - moments w 2 ^ 2 / 2 +
        8*moments w 1*u w 3 + 4*u w 4 := by
  norm_num [u,coefficient,newton]
  ring

lemma combination (h : HeatList f X) (p : 0 < t) :
    3 * exp (f t)^4 * (1 - stretch (miss f t)) ≤
      4 * exp (f t) * exp (f (3*t)) - exp (f (4*t)) := by
  have q := fourth_id (thermal X t)
  have i := u_nn (thermal_list h p) 3
  have j := u_nn (thermal_list h p) 4
  rw [moments_eq h p (by decide : 0<1),moments_eq h p (by decide : 0<2),
    moments_eq h p (by decide : 0<3),moments_eq h p (by decide : 0<4)] at q
  push_cast at q
  rw [one_mul,pow_one,miss_id] at q
  have b := rpow_pos_of_pos h.top t
  field_simp at q
  unfold stretch
  linarith only [q,mul_nonneg (mul_nonneg (exp_pos (f t)).le i) (pow_nonneg b.le 3),
    mul_nonneg j (pow_nonneg b.le 4)]

lemma expand (h : HeatList f X) (p : 0 < t) :
    exp (8*f t/3) * (1-stretch (miss f t)) ≤ exp (f (8*t/3)) := by
  apply le_of_mul_le_mul_left _ (exp_pos (4*f t/3))
  rw [← mul_assoc,← exp_add,show 4*f t/3 + 8*f t/3 = 4*f t by ring,
    show exp (4*f t) = exp (f t)^4 by simpa using exp_nat_mul (f t) 4]
  linarith only [combination h p,line h p (f t)]

#print axioms fourth_id
#print axioms combination
#print axioms expand

end YMCS.Five.Exterior.Slab.Fourth
