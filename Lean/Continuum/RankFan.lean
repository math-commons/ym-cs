import RankWiden
/-! At each step expand the spatial domain fourfold and double the time. The normalized error still squares. -/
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

def fuel (r n : ℕ) : ℝ := ((1:ℝ)/2)^(2^n : ℕ) / cost r ^ 8

lemma fuel_pos (r n : ℕ) : 0 < fuel r n := by
  have a := cost_pos r
  unfold fuel
  positivity

lemma fuel_small (r n : ℕ) {j : ℕ} (h : j ≤ 8) : cost r ^ j * fuel r n < 1 := by
  have a := cost_pos r
  unfold fuel
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
  exact (mul_lt_of_lt_one_right (pow_pos a _) (pow_lt_one₀ (by norm_num)
    (by norm_num) (by positivity))).trans_le (pow_le_pow_right₀ (cost_one r) h)

lemma fuel_succ (r n : ℕ) :
    fuel r (n+1) = (cost r ^ 4 * fuel r n)^2 := by
  have d := cost_pos r
  unfold fuel
  rw [pow_succ (2:ℕ),pow_mul]
  field_simp

lemma fuel_entry (hr : 0 < r) (hm : 0 < M) :
    ∃ N : ℕ, allowance r M (2^N) ≤ fuel r 0 := by
  have j : 0 < (r:ℝ)*M := mul_pos (by exact_mod_cast hr) hm
  obtain ⟨N,h⟩ := pow_unbounded_of_one_lt (2*cost r^4 / ((r:ℝ)*M))
    (by norm_num : (1:ℝ) < 2)
  have q := (div_lt_iff₀ j).mp h
  have u : 2*cost r^4 ≤ exp ((r:ℝ)*M*2^N) := by
    linarith only [q,add_one_le_exp ((r:ℝ)*M*2^N)]
  refine ⟨N,?_⟩
  have d := cost_pos r
  rw [allowance,fuel,pow_zero,pow_one,neg_mul,neg_mul,exp_neg]
  field_simp
  linarith only [u]

variable (S : Spectrum F)

lemma fan_step (hk : degree r ≤ K) (hr : 0 < r) (ht : 0 < t)
    (h : patch S r t K (fuel r n)) :
    patch S r (2*t) (2*K) (fuel r (n+1)) := by
  have a := cost_pos r
  have b := fuel_pos r n
  have v := grow_once S hk hr ht b.le (by
    rw [← mul_assoc,← sq]; exact fuel_small r n (by decide)) h
  have c := (degree_one r).trans hk
  have w := grow_once S (show degree r ≤ 2*K by linarith) hr ht
    (by positivity) (by
      rw [show cost r * (cost r * (cost r * (cost r * fuel r n))) =
        cost r ^ 4 * fuel r n by ring]
      exact fuel_small r n (by decide)) v
  rw [show cost r * (cost r * (cost r * (cost r * fuel r n))) =
    cost r ^ 4 * fuel r n by ring] at w
  intro x hx y hy
  have i : 2*x ∈ Set.Icc 1 (2*(2*(2*K))) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have j : 2*y ∈ Set.Icc 1 (2*(2*(2*K))) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have e := S.heat _ _ (mul_pos (one_pos.trans_le i.1) ht)
    (mul_pos (one_pos.trans_le j.1) ht)
  rw [fuel_succ,Spectrum.value,show x*(2*t) = 2*x*t by ring,show y*(2*t) = 2*y*t by ring]
  exact (thermal_double e ht _).trans (pow_le_pow_left₀
    (u_nn (thermal_list e ht) _) (w _ i _ j) _)

end LimitRank

end Exterior
end YMCS.Five
end
