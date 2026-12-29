import JointDepthPrice
/-!
# A sixth power suffices when a larger rank is acceptable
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
def relaxed (j : ℕ) := 2*j+1

lemma include_rank (j : ℕ) : j ≤ relaxed j := by unfold relaxed; omega

lemma leverage (j : ℕ) : degree (relaxed j) ≤ spare j (relaxed j) := by
  unfold spare degree relaxed
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem sixth (j : ℕ) :
    (depth j (relaxed j):ℝ)+1 ≤
      2^96 * degree (relaxed j)^6 * height (degree (relaxed j))^4 := by
  let r := relaxed j
  have h := degree_one r
  have i : degree r^2 ≤ degree r^6 * height (degree r)^4 :=
    (pow_le_pow_right₀ h (show 2 ≤ 6 by decide)).trans
      (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans h) _) (one_le_pow₀ (height_ge h)))
  have k := one_pos.trans_le h
  have v : request r (Recenter.total r (reach r))/spare j r ≤
      2^95 * (degree r^6 * height (degree r)^4) := by
    rw [div_le_iff₀ (k.trans_le (leverage j))]
    refine (request_bound r).trans ?_
    rw [show 2^95 * degree r ^ 7 * height (degree r)^4 =
      2^95 * (degree r^6 * height (degree r)^4) * degree r by ring]
    exact mul_le_mul_of_nonneg_left (leverage j) (by positivity)
  exact (rounded (include_rank _) v i).trans_eq (by rw [mul_assoc])

#print axioms include_rank
#print axioms leverage
#print axioms sixth
end YMCS.Marked.FiniteLevel.ThinDisk.Collective
