import RankGap
/-! Recover the entire limiting-rank conclusion at the sharper one-state threshold. -/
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

lemma pair_bound {w : ℕ → ℝ} (a : UnitList w) (v : 0 ≤ ε) (e : ε ≤ 1)
    (h : mass w ≤ 1 + ε/162) : u w 2 ≤ ε := by
  have k : 1 ≤ moments w 2 := mass_one (square_list a)
  have m := mass_one a
  have t := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1+ε/162+mass w by linarith)
  have g : u w 2 = ((mass w)^2-moments w 2)/2 := by
    have b : moments w 1 = mass w := by simp [moments,mass]
    norm_num [u,coefficient,newton,b]
    ring
  rw [g]
  nlinarith only [k,t,v,mul_nonneg v (sub_nonneg.mpr e)]

theorem one_expands (S : Spectrum F) (h : control F 1 3 (budget Exterior.rate 1)) :
    ∃ n : ℕ, Expanding S 1 (2^n) := by
  have p := fuel_pos 1 0
  have v := half_pos rate_pos
  obtain ⟨n,m⟩ := pow_unbounded_of_one_lt ((9+(fuel 1 0)⁻¹)/(Exterior.rate/2))
    (by norm_num : (1:ℝ) < 2)
  have l : 9+(fuel 1 0)⁻¹ ≤ exp (Exterior.rate/2 * 2^n) := by
    linarith only [(div_lt_iff₀ v).mp m,add_one_le_exp (Exterior.rate/2 * 2^n)]
  have a : (9:ℝ)^1 ≤ exp (Exterior.rate/2 * 2^n) := by
    rw [pow_one]; linarith [inv_pos.mpr p]
  have b : exp (-(Exterior.rate/2) * 2^n) ≤ fuel 1 0 := by
    rw [neg_mul,exp_neg]
    exact (inv_le_comm₀ (exp_pos _) p).mpr (by linarith)
  have t : 0 < (2:ℝ)^n := by positivity
  have i {x : ℝ} (hx : x ∈ wide 1) :
      x*2^n ∈ Set.Icc ((2:ℝ)^n) (2^1*(2^n*3)) := by
    have d : x ≤ 4 := by
      have q := hx.2
      norm_num [degree] at q
      exact q
    exact ⟨le_mul_of_one_le_left t.le hx.1,by linarith [mul_le_mul_of_nonneg_right d t.le]⟩
  refine ⟨n,expanding_of_patch one_pos t ?_⟩
  intro x hx y hy
  have w := S.heat _ _ (mul_pos (wide_pos hx) t) (mul_pos (wide_pos hy) t)
  have c := (wider S.tr h n 1 a (i hx) (i hy) _ w).1
  refine pair_bound (thermal_list w t) p.le
    (by simpa using (fuel_small 1 0 (Nat.zero_le 8)).le) ?_
  rw [mass,(thermal_sum w t).tsum_eq,← top_plus w t,add_div,div_self (rpow_pos_of_pos w.top _).ne']
  linarith only [c,b]

theorem one_stable (a : Trace F) (c : ContinuousOn (onSquare F) square)
    (i : delta F ≤ 1/51200) (j : exp (logB F) ≤ 5/4) : Stable F 1 := by
  obtain ⟨S⟩ := spectra a
  obtain ⟨n,h⟩ := one_expands S (one_count_input a c i j)
  have p : 0 < (2:ℝ)^n := by positivity
  obtain ⟨z,w⟩ := h.pressure p
  obtain ⟨A,_,l⟩ := h.cube_limit p w
  have q := h.uniform p w l
  obtain ⟨d,u,v,e⟩ := h.integer p w q
  exact ⟨z,d,u,v,by rwa [← e,log_exp]⟩

end LimitRank

end Exterior
end YMCS.Five
end
