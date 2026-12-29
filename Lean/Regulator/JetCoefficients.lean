import QuadraticPrice

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation SeriesGradient
variable {J : Type}

namespace Jet
variable {I : Type} [Fintype I] {f g : ℝ → ℂ} {d : ℕ} (c : ℕ → ℂ)

def Expands (f : ℝ → ℂ) (c : ℕ → ℂ) :=
  small 4 (fun t => f t - poly 4 c t)

lemma match_coefficients {a : ℕ → ℂ} (q : Expands f c) (w : Expands f a) (n : ℕ) (p : n ≤ 4) :
    c n = a n := by
  have v := (show small 4 _ from w).sub (show small 4 _ from q)
  rw [sub_zero] at v
  apply sub_eq_zero.mp
  change (c-a) n = 0
  refine vanishes (c-a) (d := 4) (v.congr' (Eventually.of_forall fun t => ?_)) n p
  simp only [poly,Pi.sub_apply,mul_sub,sum_sub_distrib]
  ring

theorem to_second {q : ℂ} (v : Expands f c)
    (lim : Tendsto (fun t => f t/(t:ℂ)^2) (𝓝[≠] (0:ℝ)) (𝓝 q)) :
    c 0 = 0 ∧ c 1 = 0 ∧ c 2 = q := by
  have i : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have t : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto _).comp i
  have e : small 4 (fun t => f t - poly 4 c t) := v
  have k := (((lim.sub (e.mul (t.pow 2))).sub_const q).sub (t.mul_const (c 3))).sub
    ((t.pow 2).mul_const (c 4))
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,sub_zero,sub_self] at k
  have a : small 2 (poly 2 (fun i => c i - if i = 2 then q else 0)) := by
    refine k.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have n : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    norm_num [poly,sum_range_succ]
    field_simp
    ring
  exact ⟨by simpa using vanishes _ a 0 (by decide),by simpa using vanishes _ a 1 (by decide),
    by simpa [sub_eq_zero] using vanishes _ a 2 le_rfl⟩

lemma terms (a : c 0 = 0) (b : c 1 = 0) (x : ℝ) :
    poly 4 c x = (x:ℂ)^2 * c 2 + (x:ℂ)^3 * c 3 + (x:ℂ)^4 * c 4 := by
  norm_num [poly,sum_range_succ,a,b]

end Jet
end
end YMCS.Degrees
