import SpanExpense
/-!
# The initial cost is bounded by a seventh power and one logarithm
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Bridge
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

lemma seventh (e : 1 ≤ y) (p : 0 ≤ x) (v : x ≤ 2^21 * y^3) :
    128 * log y * (2*x)^2 ≤ 2^51 * y^6 * height y := by
  have k := log_nonneg e
  have u : log y ≤ height y := by unfold height; linarith
  have m := k.trans u
  calc
    _ ≤ 128 * height y * (2*(2^21 * y^3))^2 := by gcongr
    _ = _ := by ring

lemma fee_bound (r : ℕ) : fee r (shape r) ≤ 2^51 * degree r ^ 6 * height (degree r) :=
  seventh (degree_one r) (zero_le_one.trans (degree_one (shape r))) (shape_bound r)

theorem start (r : ℕ) : budget r (shape r) + 1 ≤ 2^52 * degree r ^ 7 * height (degree r) := by
  have g := degree_one r
  have h := height_ge g
  have p : degree r ≤ degree r^7 := le_self_pow₀ g (by decide)
  have u := p.trans (le_mul_of_one_le_right (zero_le_one.trans (g.trans p)) h)
  have v : log (degree r) ≤ height (degree r) := by unfold height; linarith
  have m := mul_le_mul_of_nonneg_left v (zero_le_one.trans g)
  have b := m.trans (mul_le_mul_of_nonneg_right p (zero_le_one.trans h))
  have e := mul_le_mul_of_nonneg_left (fee_bound r) (zero_le_one.trans g)
  have k := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show (0:ℝ) < 128 by norm_num)) (zero_le_one.trans g)
  unfold budget
  linarith only [e,b,k,u,g]

lemma power_room {a b k : ℕ} (ha : a ≤ 100) (hb : b+k ≤ 14) (r : ℕ) :
    2^a * degree r ^ b * height (degree r)^k ≤ 2^100 * degree r ^ 14 := by
  have j := degree_one r
  have p := one_pos.trans_le j
  have u := one_pos.trans_le (height_ge j)
  calc
    _ ≤ (2:ℝ)^100 * degree r ^ b * degree r^k := by
      have z := height_le j
      gcongr
      norm_num
    _ ≤ _ := by rw [mul_assoc,← pow_add]; exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_right₀ j hb) (by positivity)

#print axioms fee_bound
#print axioms start
#print axioms power_room
end YMCS.Marked.FiniteLevel.ThinDisk.Bridge
