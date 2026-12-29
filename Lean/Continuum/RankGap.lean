import RankCluster
/-! Energy splittings inside the surviving band and a common positive separation above it. Time is set equal to the lower length bound. -/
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

variable {S : Spectrum F} {d i : ℕ} {A μ : ℝ}

lemma log_square (a : 1/3 ≤ x) : (log x)^2 ≤ 9*(x-1)^2 := by
  have p : 0 < x := by linarith
  have u := log_le_sub_one_of_pos p
  have v := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at v
  have g := mul_le_mul_of_nonneg_right v p.le
  rw [sub_mul,inv_mul_cancel₀ p.ne'] at g
  rcases le_total 1 x with h|h
  · have e := log_nonneg h
    nlinarith only [sq_nonneg (x-1),mul_le_mul u u e (by linarith)]
  have e := log_nonpos p.le h
  have l : -log x ≤ 3*(1-x) := by
    linarith only [g,mul_le_mul_of_nonneg_left a (neg_nonneg.mpr e)]
  nlinarith only [mul_le_mul l l (neg_nonneg.mpr e) (by linarith)]

def Split (X : ℕ → ℝ) (d : ℕ) (t b ε μ : ℝ) :=
  (∀ i < d, 0 < X i ∧ (t*(energy X i + b))^2 ≤ 108*ε) ∧
  ∀ i, d ≤ i → 0 < X i → μ/2 ≤ energy X i - energy X 0

lemma Cluster.kept (w : Cluster (weights S z t x y) d ε) (p : 0 < t)
    (a : 0 < x) (b : 0 < y) (u : i < d) :
    0 < S.L x y i ∧ (t*(energy (S.L x y) i + z*(x*y)))^2 ≤ 108*ε := by
  have h := S.heat _ _ a b
  have c := (w.1 i).mp u
  have q : 0 < S.L x y i := by
    by_contra! r
    have e := le_antisymm r (h.1 i)
    rw [weights,e,Real.zero_rpow p.ne',zero_div] at c
    norm_num at c
  have k := (log_square c).trans (mul_le_mul_of_nonneg_left
    (w.2.1 i u) (by norm_num : (0:ℝ) ≤ 9))
  rw [weights,log_div (rpow_pos_of_pos q t).ne' (exp_pos _).ne',
    log_exp,log_rpow q] at k
  refine ⟨q,?_⟩
  unfold ShortTrace.energy
  linarith only [k]

lemma Cluster.above (w : Cluster (weights S z t x y) d (A*exp (-μ*t)))
    (p : 0 < t) (a : 0 < x) (b : 0 < y) (hd : 0 < d)
    (e : 48*A ≤ exp (μ/2*t)) (u : d ≤ i) (q : 0 < S.L x y i) :
    μ/2 ≤ energy (S.L x y) i - energy (S.L x y) 0 := by
  have h := S.heat _ _ a b
  have v := three S z p a b
  have l := (summable_nat_add_iff d).mpr v.first.summable
  have f := (l.le_tsum (i-d) (fun _ _ => v.nn _)).trans w.2.2
  simp only [Nat.sub_add_cancel u] at f
  have k : thermal (S.L x y) t i ≤ exp (-(μ/2)*t) := by
    rw [weight_thermal S z t a b i] at f
    have l₀ := mul_le_mul_of_nonneg_left ((w.1 0).mp hd) ((thermal_list h p).nn i)
    have j := mul_le_mul_of_nonneg_right e (exp_pos (-μ*t)).le
    rw [← exp_add,show μ/2*t + -μ*t = -(μ/2)*t by ring] at j
    linarith only [j,l₀,f]
  have o : exp (-t*(energy (S.L x y) i - energy (S.L x y) 0)) =
      thermal (S.L x y) t i := by
    rw [mul_sub,exp_sub,heat_term q,heat_term h.top]; rfl
  rw [← o,exp_le_exp] at k
  apply le_of_mul_le_mul_left _ p
  linarith only [k]

theorem Fast.band (h : Fast F z d A μ) (hd : 0 < d) (l : Uniform F z (log d))
    (S : Spectrum F) (m : 0 < μ) (k : 1 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ x ∈ Set.Icc L (K*L), ∀ y ∈ Set.Icc L (K*L),
      Split (S.L x y) d L (z*(x*y)) (A*exp (-μ*L)) μ := by
  have q : 0 < μ/2 := by linarith
  filter_upwards [eventually_gt_atTop 0,h.cluster hd l S k,
    eventually_ge_atTop (48*A/(μ/2))] with L p b e
  intro x hx y hy
  have u := p.trans_le hx.1
  have v := p.trans_le hy.1
  have w := b _ ⟨le_rfl,le_mul_of_one_le_left p.le k⟩ _ hx _ hy
  have f : 48*A ≤ exp (μ/2*L) := by linarith only [(div_le_iff₀ q).mp e,add_one_le_exp (μ/2*L)]
  exact ⟨fun _ i => w.kept p u v i,fun _ i j => w.above p u v hd f i j⟩

end LimitRank

end Exterior
end YMCS.Five
end
