import CellTargets
/-!
# Explicit budget for cooling on the translation grid
All estimates use powers of two. No logarithmic numerical approximations enter.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

variable {r : ℕ} {ε : ℝ}

def widthAt (r : ℕ) := 16*(r+1)
def timeAt (r : ℕ) := 32*(r+1)
def spanAt (r : ℕ) := 2^14*(r+1)^2
def linearCost (r : ℕ) : ℝ := 16*((r:ℝ)+1)*3^(2*widthAt r)
def axisCost (r : ℕ) : ℝ := 32*((r:ℝ)+1)^3 * linearCost r
def startAt (r : ℕ) : ℝ := 2^99 * ((r:ℝ)+1)^9 * tolerance r

lemma timeAt_pos (r : ℕ) : 0 < timeAt r := by unfold timeAt; omega
lemma timeAt_even (r : ℕ) : Even (timeAt r) := by
  unfold timeAt
  exact Even.mul_right (by decide : Even (32:ℕ)) _

lemma covers (r : ℕ) : widthAt r * timeAt r ≤ spanAt r := by
  unfold widthAt timeAt spanAt
  nlinarith [Nat.zero_le r,sq_nonneg (r:ℤ)]

lemma seed_exact (r : ℕ) : startAt r = 1/(2:ℝ)^21 := by
  unfold startAt tolerance
  have h : 0 < (r:ℝ)+1 := by positivity
  field_simp

lemma axis_lower (r : ℕ) : 1 ≤ axisCost r := by
  have p : 1 ≤ (r:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have q : 1 ≤ linearCost r := by
    refine one_le_mul_of_one_le_of_one_le ?_ (one_le_pow₀ (by norm_num))
    exact one_le_mul_of_one_le_of_one_le (by norm_num) p
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ p)) q

lemma axis_formula (r : ℕ) : axisCost r =
    2^9*((r:ℝ)+1)^4 * 3^(32*(r+1)) := by
  unfold axisCost linearCost widthAt
  rw [show 2*(16*(r+1)) = 32*(r+1) by omega]
  ring

lemma axis_upper (r : ℕ) : axisCost r ≤ (2:ℝ)^(77*(r+1)) := by
  have p : (r:ℝ)+1 ≤ 2^(r+1) := by exact_mod_cast (Nat.lt_two_pow_self (n:=r+1)).le
  have n : (2:ℝ)^9 ≤ 2^(9*(r+1)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [axis_formula]
  calc
    _ ≤ (2:ℝ)^(9*(r+1)) * (2^(r+1))^4 * (2^2)^(32*(r+1)) := by
      gcongr
      norm_num
    _ = _ := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
      congr 1
      omega

theorem cold (r : ℕ) : axisCost r ^ 4 * startAt r ^ timeAt r ≤ (3/4:ℝ)*(3/4) := by
  have c : 0 < axisCost r := one_pos.trans_le (axis_lower _)
  rw [seed_exact,div_pow,one_pow,← mul_div_assoc,mul_one,← pow_mul]
  have y : axisCost r ^ 4 * 2 ≤ (2:ℝ)^(21*timeAt r) := by
    calc
      _ ≤ ((2:ℝ)^(77*(r+1)))^4 * 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c.le (axis_upper r) _) (by norm_num)
      _ = (2:ℝ)^(77*(r+1)*4 + 1) := by rw [← pow_mul,pow_add,pow_one]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by unfold timeAt; omega)
  apply le_trans _ (by norm_num : (1:ℝ)/2 ≤ 3/4*(3/4))
  exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by rwa [one_mul])

#print axioms timeAt_even
#print axioms covers
#print axioms seed_exact
#print axioms axis_lower
#print axioms axis_upper
#print axioms cold

end FiveBox
end YMCS.Marked.FiniteLevel
