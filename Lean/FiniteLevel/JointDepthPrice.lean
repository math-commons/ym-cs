import JointGate
/-!
# The exact rank costs at most a seventh power and four logarithms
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

lemma request_bound (r : ℕ) :
    request r (Recenter.total r (reach r)) ≤ 2^95 * degree r^7 * height (degree r)^4 := by
  have h := degree_one r
  have g := height_ge h
  have i : degree r ≤ degree r^7 := le_self_pow₀ h (by decide)
  have e : log (degree r) ≤ height (degree r)^4 :=
    le_trans (b:=height (degree r)) (by unfold height; linarith) (le_self_pow₀ g (by decide))
  have v := mul_le_mul i e (log_nonneg h) (zero_le_one.trans (h.trans i))
  have k := mul_nonneg (zero_le_one.trans (h.trans i)) (log_nonneg h |>.trans e)
  unfold request
  linarith only [total_bound r,v,k]

lemma rounded (q : j ≤ r)
    (h : request r (Recenter.total r (reach r))/spare j r ≤ 2^95 * B)
    (v : degree r ^ 2 ≤ B) : (depth j r:ℝ)+1 ≤ 2^96*B := by
  have g := div_nonneg (request_nn r (total_nn r (reach_four r))) (zero_le_one.trans (spare_ge q))
  have b := Nat.ceil_lt_add_one (add_nonneg (show 0 ≤ 256*(degree r)^2 by positivity) g)
  have i : 1 ≤ degree r^2 := one_le_pow₀ (degree_one r)
  rw [depth,Nat.cast_add,Nat.cast_one]
  linarith only [b,h,v,i]

theorem polylog (r : ℕ) :
    (threshold r:ℝ)+1 ≤ 2^96 * degree r^7 * height (degree r)^4 := by
  have h := degree_one r
  have v : degree r^2 ≤ degree r^7 * height (degree r)^4 :=
    (pow_le_pow_right₀ h (show 2 ≤ 7 by decide)).trans
      (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans h) _) (one_le_pow₀ (height_ge h)))
  have e := div_le_self (request_nn r (total_nn r (reach_four r))) (spare_ge (le_refl r))
  exact (rounded le_rfl (e.trans ((request_bound r).trans_eq (mul_assoc _ _ _))) v).trans_eq
    (by ring)

theorem polynomial (r : ℕ) : threshold r + 1 ≤ 2^106 * (r+1)^8 := by
  have p := one_pos.trans_le (degree_one r)
  have v := mul_le_mul_of_nonneg_left (height_four (degree_one r))
    (show 0 ≤ (2:ℝ)^96 * degree r^7 by positivity)
  have z : (threshold r:ℝ)+1 ≤ 2^106 * degree r^8 :=
    (polylog r).trans (v.trans_eq (by ring))
  unfold degree at z
  exact_mod_cast z

#print axioms request_bound
#print axioms rounded
#print axioms polylog
#print axioms polynomial
end YMCS.Marked.FiniteLevel.ThinDisk.Collective
