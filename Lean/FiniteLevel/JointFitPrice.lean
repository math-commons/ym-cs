import JointAllowance
/-!
# The sixth-root allowance fits the relaxed ceiling
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Collective
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Recenter
open Bridge (height height_ge)
lemma within (u : 2 ≤ price n) : 4*price n ≤ length n := by
  have h := height_ge (length_one n)
  have g : price n ≤ price n ^ 6 := le_self_pow₀ (by linarith) (by decide)
  refine le_trans ?_ (price_eq n).le
  have c := price_pos n
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))
  · exact mul_le_mul (by norm_num) g (price_pos n).le (by positivity)

theorem fit (u : 2 ≤ price n) : depth ⌈price n⌉₊ (relaxed ⌈price n⌉₊) ≤ n := by
  have p := price_pos n
  have v : degree (relaxed ⌈price n⌉₊) ≤ 4*price n := by
    unfold degree relaxed
    push_cast
    linarith only [Nat.ceil_lt_add_one p.le,u]
  have b := one_pos.trans_le (degree_one (relaxed ⌈price n⌉₊))
  have d : height (degree (relaxed ⌈price n⌉₊)) ≤ height (length n) :=
    add_le_add le_rfl (Real.log_le_log b (v.trans (within u)))
  have k := one_pos.trans_le (height_ge (degree_one (relaxed ⌈price n⌉₊)))
  have a : (depth ⌈price n⌉₊ (relaxed ⌈price n⌉₊):ℝ)+1 ≤ length n := by
    calc
      _ ≤ _ := sixth _
      _ ≤ 2^96 * (4*price n)^6 * height (length n)^4 := by gcongr
      _ = 2^108 * price n ^ 6 * height (length n)^4 := by ring
      _ = length n := price_eq n
  unfold length at a
  exact Nat.cast_le.mp (show (depth ⌈price n⌉₊ (relaxed ⌈price n⌉₊):ℝ) ≤ (n:ℝ) by linarith only [a])

#print axioms within
#print axioms fit
end YMCS.Marked.FiniteLevel.ThinDisk.Collective
