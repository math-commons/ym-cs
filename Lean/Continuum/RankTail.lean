import RankPin
/-! Exponential estimate for the absolute tail above the surviving count on a growing interval of spatial periods. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

namespace LimitRank
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {d : ℕ} {S : Spectrum F} {T : ℝ}

def speed (d : ℕ) := log 2 / (d:ℝ)
def decay (d n : ℕ) := exp (-speed d * (2:ℝ)^n)
def lossAt (d n : ℕ) := degree d * ((d.factorial:ℝ) * decay d n)

lemma speed_pos (hd : 0 < d) : 0 < speed d :=
  div_pos (log_pos (by norm_num)) (by exact_mod_cast hd)

lemma loss_pos (d n : ℕ) : 0 < lossAt d n := by
  have a := one_pos.trans_le (degree_one d)
  have b := Nat.factorial_pos d
  unfold lossAt decay
  positivity

lemma loss_anti (hd : 0 < d) : Antitone (lossAt d) := by
  intro n j e
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (degree_one _))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (pow_le_pow_right₀ (by norm_num) e) (neg_nonpos.mpr (speed_pos hd).le))

lemma fuel_le (hd : 0 < d) (n : ℕ) :
    (d.factorial:ℝ)*fuel d n ≤ ((d.factorial:ℝ)*decay d n)^d := by
  have i : (1:ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  have q : 0 < (d:ℝ) := by exact_mod_cast hd
  have a : decay d n ^ d = ((1:ℝ)/2)^(2^n:ℕ) := by
    rw [decay,← exp_nat_mul,speed,show (d:ℝ)*(-(log 2/d)*2^n) =
      -log 2 * ((2^n:ℕ):ℝ) by push_cast; field_simp]
    rw [mul_comm,exp_nat_mul,exp_neg,exp_log (by norm_num : (0:ℝ) < 2),one_div]
  rw [mul_pow,a]
  exact mul_le_mul (by simpa using pow_le_pow_right₀ i hd)
    (div_le_self (by positivity) (one_le_pow₀ (cost_one _) (n := 8)))
    (fuel_pos d n).le (by positivity)

lemma Expanding.cold (h : Expanding S d T) (hT : 0 < T) (hd : 0 < d)
    (a : t ∈ region T n) (b : x ∈ region T n) (c : y ∈ region T n) :
    ∑' i, thermal (S.L x y) t (i+d) ≤ (d.factorial:ℝ)*decay d n := by
  obtain ⟨j,hx,rfl⟩ := region_scale d hT b
  obtain ⟨k,hy,rfl⟩ := region_scale d hT c
  have w := S.heat _ _ (in_pos hT b) (in_pos hT c)
  have p := side_pos hT n
  have v := (summable_nat_add_iff d).mpr (thermal_list w (in_pos hT a)).sum
  have u := (summable_nat_add_iff d).mpr (thermal_list w p).sum
  refine (v.tsum_le_tsum (fun i => thermal_anti w p a.1 (i+d)) u).trans ?_
  by_contra! e
  have m := pow_lt_pow_left₀ e (by unfold decay; positivity) hd.ne'
  exact m.not_ge ((h.bounds hT hx hy).2.trans (fuel_le hd n))

def head (S : Spectrum F) (z : ℝ) (d : ℕ) : Box :=
  fun t x y => ∑ i ∈ range d, weights S z t x y i

lemma Expanding.restore (h : Expanding S d T) (hT : 0 < T) (hd : 0 < d)
    (a : t ∈ region T n) (b : x ∈ region T n) (c : y ∈ region T n)
    (u : Z F z t x y ≤ d+1) :
    |Z F z t x y - head S z d t x y| ≤ lossAt d n := by
  have p := in_pos hT a
  have q := in_pos hT b
  have l := in_pos hT c
  have v := three S z p q l
  have m := (le_hasSum v.first 0 (fun i _ => v.nn i)).trans u
  have k := v.first.summable.sum_add_tsum_nat_add d
  rw [v.first.tsum_eq] at k
  have e : Z F z t x y - head S z d t x y = ∑' i, weights S z t x y (i+d) := by
    unfold head; linarith only [k]
  rw [e,abs_of_nonneg (tsum_nonneg (fun _ => v.nn _))]
  rw [show (fun i => weights S z t x y (i+d)) =
    (fun i => thermal (S.L x y) t (i+d) * weights S z t x y 0) from
      funext (fun i => weight_thermal S z t q l (i+d))]
  rw [tsum_mul_right,mul_comm]
  exact mul_le_mul m (h.cold hT hd a b c)
    (tsum_nonneg (fun _ => (thermal_list (S.heat _ _ q l) p).nn _))
      (zero_le_one.trans (degree_one d))

end LimitRank

end Exterior
end YMCS.Five
end
