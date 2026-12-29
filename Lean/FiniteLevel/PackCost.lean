import PackLog
/-!
# The compressed charge and exterior demand cost at most a polynomial times six to the rank in logarithmic units
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Pack

lemma rank_poly : Growth 1 (fun r => (r:ℝ)) :=
  degree_poly.smaller (fun _ => Nat.cast_nonneg _) (fun r => by unfold degree; linarith)

lemma rank_plus : Growth 1 (fun r => ((r+1:ℕ):ℝ)) := by
  simp_rw [← degree_cast]
  exact degree_poly

lemma log_degree : Growth 1 (fun r => log (degree r)) := degree_poly.six.logs degree_one

lemma log_power {f : ℕ → ℝ} {n : ℕ → ℕ} (h : Growth 1 f) (a : ∀ r, 1 ≤ f r)
    (k : Growth 6 (fun r => (n r:ℝ))) : Growth 6 (fun r => log (f r ^ (n r))) := by
  simp_rw [Real.log_pow]
  exact k.right (h.six.logs a)

lemma log_charge : Growth 6 (fun r => log (charge r)) := by
  have p := log_power (n:=fun r => r+1) degree_poly degree_one rank_plus.six
  have q := log_power (n:=fun r => r)
    (((constant (by norm_num : (0:ℝ) ≤ 2)).left degree_poly).add
      (constant (by norm_num : (0:ℝ) ≤ 2)))
    (fun r => by linarith [degree_one r]) rank_poly.six
  have v := log_power (n:=hops) (constant (by norm_num : (0:ℝ) ≤ 3))
    (fun _ => by norm_num) hops_growth
  have A (r : ℕ) : 1 ≤ degree r ^ (r+1) := one_le_pow₀ (degree_one _)
  have B (r : ℕ) : 1 ≤ (2*degree r+2)^r := one_le_pow₀ (by linarith [degree_one r])
  have C (r : ℕ) : 1 ≤ (3:ℝ)^hops r := one_le_pow₀ (by norm_num)
  have H (r : ℕ) : 1 ≤ degree r ^ (r+1)+(2*degree r+2)^r := by linarith [A r,B r]
  have u := v.log_mul (p.log_add q A B) C H
  exact (u.log_add q (fun r => one_le_mul_of_one_le_of_one_le (C r) (H r)) B).log_mul
    p loss_one A

lemma log_upper : Growth 1 (fun r => log (upper r)) := by
  have w := (constant (by norm_num : (0:ℝ) ≤ 2)).left degree_poly
  have p := (constant (by norm_num : (0:ℝ) ≤ 128)).left log_degree
  have v := log_degree.add (p.left (w.left w))
  have e : (fun r => log (upper r)) =
      (fun r => log (degree r) + rate r * (2*degree r * (2*degree r))) := by
    funext r
    rw [upper,Real.log_div (one_pos.trans_le (degree_one r)).ne' (exp_pos _).ne',
      log_exp,sq,sub_neg_eq_add]
  rw [e]
  exact v

lemma demand_growth : Growth 6 need := by
  have b := (rank_plus.left log_upper).six
  have a := (constant (log_nonneg (by norm_num : (1:ℝ) ≤ 2))).six
  have q := ((constant (by norm_num : (0:ℝ) ≤ 4)).left log_charge)
  have eq : ∀ r, need r = ((r+1:ℕ):ℝ) * log (upper r) + (log 2 + 4*log (charge r)) := by
    intro r
    have p := one_pos.trans_le (degree_one r)
    have u : 0 < upper r := div_pos p (exp_pos _)
    have y := charge_pos r
    rw [need,reserve,pow_zero,pow_one,Real.log_div (by positivity) (by positivity),
      Real.log_div (by norm_num) (by positivity),one_div,log_inv,log_pow,log_pow]
    push_cast
    rw [max_eq_right]
    · ring
    have z := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have t := log_nonneg (charge_one r)
    have v := log_upper.nn r
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) v]
  exact (b.add (a.add q)).smaller need_nn (fun r => (eq r).le)

#print axioms rank_poly
#print axioms rank_plus
#print axioms log_degree
#print axioms log_power
#print axioms log_charge
#print axioms log_upper
#print axioms demand_growth
end Pack
end YMCS.Marked.FiniteLevel.ThinDisk
