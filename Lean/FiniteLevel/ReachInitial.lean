import ReachShortPrice
/-!
# The terminal precision costs a single power of rank and one logarithm
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Recenter
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Bridge

lemma reach_le (r : ℕ) : reach r ≤ 2^20 * degree r^3 := by
  unfold degree reach
  exact_mod_cast Corner.cubic r

lemma reach_price (r : ℕ) :
    reach r ≤ 2^24 * degree r^3 ∧ 4*reach r ≤ 2^24 * degree r^3 := by
  constructor <;> linarith only [reach_le r,one_le_pow₀ (degree_one r) (n:=3)]

lemma start (r : ℕ) : finalCost r + 1 ≤ 2^8 * degree r * height (degree r) := by
  have g := degree_one r
  have e := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show (0:ℝ) < 128 by norm_num)) (zero_le_one.trans g)
  have u := mul_nonneg (zero_le_one.trans g) (log_nonneg g)
  unfold finalCost target loss height
  linarith only [u,g,e]

lemma precision_bound (r : ℕ) :
    precision r (reach r)+1 ≤ 2^43 * degree r^4 * height (degree r)^2 := by
  have q := power_room (a:=8) (b:=1) (k:=1) (by decide) (by decide) r
  rw [pow_one,pow_one] at q
  exact (pay (degree_one r) (reach_four r) (reach_price r).1 (final_nn r) (start r) q).trans_eq
    (by ring)

#print axioms reach_le
#print axioms reach_price
#print axioms start
#print axioms precision_bound
end YMCS.Marked.FiniteLevel.ThinDisk.Recenter
