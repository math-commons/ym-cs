import RankStable
/-! Restart the expanding-square theorem at the surviving count. Pin the entire threshold set, uniformly over bounded aspect ratios. -/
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

variable {S : Spectrum F} {T : ℝ} {d : ℕ}

lemma Uniform.near (l : Uniform F z (log d)) (hd : 0 < d) (K : ℝ) (e : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ t ∈ Set.Icc L (K*L), ∀ x ∈ Set.Icc L (K*L), ∀ y ∈ Set.Icc L (K*L),
      |Z F z t x y - (d:ℝ)| < ε := by
  simpa only [exp_log (by exact_mod_cast hd : (0:ℝ) < d)] using l.trace K e

theorem Uniform.restart (l : Uniform F z (log d)) (hd : 0 < d) (S : Spectrum F) :
    ∃ T : ℝ, 0 < T ∧ Expanding S d T := by
  let ε := min (1/2) (fuel d 0 / factor d)
  have e : 0 < ε := lt_min (by norm_num) (div_pos (fuel_pos _ _) (factor_pos _))
  have q : factor d * ε ≤ fuel d 0 := by
    rw [mul_comm]; exact (le_div_iff₀ (factor_pos _)).mp (min_le_right _ _)
  have a : factor d * ε < 1 := q.trans_lt (by simpa using fuel_small d 0 (Nat.zero_le 8))
  obtain ⟨T,p,b⟩ := ((eventually_gt_atTop (0:ℝ)).and (l.near hd (2*degree d) e)).exists
  have i {x : ℝ} (hx : x ∈ wide d) : x*T ∈ Set.Icc T (2*degree d*T) :=
    ⟨le_mul_of_one_le_left p.le hx.1,mul_le_mul_of_nonneg_right hx.2 p.le⟩
  refine ⟨T,p,expanding_of_patch hd p ?_⟩
  intro x hx y hy
  have w := S.heat _ _ (mul_pos (wide_pos hx) p) (mul_pos (wide_pos hy) p)
  refine (fit_value (z := z*(T*(x*T)*(y*T))) w p hd le_rfl e.le
    (min_le_left _ _) a ?_).trans q
  intro m hm k
  have u := b _ (i (Spectrum.multiple hm k)) _ (i hx) _ (i hy)
  unfold Z excess at u
  rw [show (m:ℝ)*(z*(T*(x*T)*(y*T))) = z*(m*T*(x*T)*(y*T)) by ring]
  exact u.le

lemma equal_nat {i j : ℕ} (a : |(i:ℝ)-j| < 1) : i = j := by
  rw [abs_lt] at a
  have p : i < j+1 := by exact_mod_cast (show (i:ℝ) < j+1 by linarith)
  have q : j < i+1 := by exact_mod_cast (show (j:ℝ) < i+1 by linarith)
  omega

def Pin (S : Spectrum F) (z : ℝ) (d : ℕ) (t x y : ℝ) :=
  ∀ i : ℕ, i < d ↔ 1/3 ≤ weights S z t x y i

theorem Uniform.pin (l : Uniform F z (log d)) (hd : 0 < d) (S : Spectrum F)
    (k : 1 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ t ∈ Set.Icc L (K*L), ∀ x ∈ Set.Icc L (K*L), ∀ y ∈ Set.Icc L (K*L),
      Pin S z d t x y ∧ Z F z t x y ≤ d+1 := by
  filter_upwards [eventually_gt_atTop 0,l.near hd (3*K) (by norm_num : (0:ℝ) < 1/20)]
    with L p b
  intro t ht x hx y hy
  have a := p.trans_le ht.1
  have u := p.trans_le hx.1
  have v := p.trans_le hy.1
  have e : Set.Icc L (K*L) ⊆ Set.Icc L (3*K*L) :=
    Set.Icc_subset_Icc le_rfl (by nlinarith)
  have q := b t (e ht) _ (e hx) _ (e hy)
  obtain ⟨j,c,f⟩ := (three S z a u v).near q.le
    (b _ ⟨by linarith [ht.1],by linarith [ht.2]⟩ _ (e hx) _ (e hy)).le
    (b _ ⟨by linarith [ht.1],by linarith [ht.2]⟩ _ (e hx) _ (e hy)).le
  have d' : j = d := equal_nat (f.trans_lt (by norm_num))
  subst j
  exact ⟨c,by linarith [(abs_lt.mp q).2]⟩

end LimitRank

end Exterior
end YMCS.Five
end
