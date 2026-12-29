import ReachBills
/-!
# An eighth-power bound with four logarithms on the sufficient aspect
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
lemma height_four (h : 1 ≤ x) : height x ^ 4 ≤ 2^10*x := by
  have p := one_pos.trans_le h
  have k : height x ≤ 4 * exp (height x / 4) := by
    linarith only [Real.add_one_le_exp (height x / 4)]
  have g := pow_le_pow_left₀ (zero_le_one.trans (height_ge h)) k 4
  rw [mul_pow,← Real.exp_nat_mul,
    show ((4:ℕ):ℝ)*(height x/4) = height x by push_cast; ring,
    height,exp_add,exp_log p] at g
  unfold height
  linarith only [g,mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le p.le,p]

lemma freeze_cost (r : ℕ) :
    Arc.freeze r (total r (reach r)) ≤ 2^96 * degree r^7 * height (degree r)^4 := by
  have h := degree_one r
  have t := height_ge h
  have j : degree r ≤ degree r^7 := le_self_pow₀ h (by decide)
  have e : (r:ℝ)+2 ≤ 2*degree r^7 := by
    have u : degree r = (r:ℝ)+1 := rfl
    linarith only [u,j,h]
  have z : log (degree r) ≤ height (degree r)^4 :=
    le_trans (b:=height (degree r)) (by unfold height; linarith)
      (le_self_pow₀ t (by decide))
  have v := mul_le_mul e z (log_nonneg h)
    (mul_nonneg (by norm_num) (zero_le_one.trans (h.trans j)))
  have d := one_le_mul_of_one_le_of_one_le (h.trans j) (one_le_pow₀ t (n:=4))
  unfold Arc.freeze
  linarith only [total_bound r,v,d]

theorem polylog (r : ℕ) :
    (threshold r:ℝ)+1 ≤ 2^97 * degree r^8 * height (degree r)^4 := by
  have h := degree_one r
  have p := one_pos.trans_le h
  have k := height_ge h
  have a : 1 ≤ degree r ^ 2 := one_le_pow₀ h
  have v : degree r ^ 2 ≤ degree r ^ 8 * height (degree r)^4 :=
    (pow_le_pow_right₀ h (show 2 ≤ 8 by decide)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ k))
  have m := mul_le_mul_of_nonneg_left (freeze_cost r) p.le
  have u := Arc.freeze_nn (total_nn r (reach_four r)) r
  have z := Nat.ceil_lt_add_one (show 0 ≤ 256*(degree r)^2 +
    degree r * Arc.freeze r (total r (reach r)) by positivity)
  change ((⌈256*(degree r)^2 + degree r * Arc.freeze r
    (total r (reach r))⌉₊ + 1 : ℕ):ℝ)+1 ≤ _
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [m,v,z,a]

theorem polynomial (r : ℕ) : threshold r + 1 ≤ 2^107 * (r+1)^9 := by
  have p := one_pos.trans_le (degree_one r)
  have v := mul_le_mul_of_nonneg_left (height_four (degree_one r))
    (show 0 ≤ (2:ℝ)^97 * degree r^8 by positivity)
  have z : (threshold r:ℝ)+1 ≤ 2^107 * degree r^9 :=
    (polylog r).trans (v.trans_eq (by ring))
  unfold degree at z
  exact_mod_cast z

#print axioms polylog
#print axioms polynomial
#print axioms height_four
#print axioms freeze_cost
end YMCS.Marked.FiniteLevel.ThinDisk.Recenter
