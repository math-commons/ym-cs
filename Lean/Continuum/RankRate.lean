import RankExponential
/-! A common exponential rate in the shortest side, for every fixed aspect bound. Only the starting scale depends on that bound. -/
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

variable {S : Spectrum F} {d : ℕ} {T A μ : ℝ}

def Fast (F : Box) (z : ℝ) (d : ℕ) (A μ : ℝ) :=
  ∀ K : ℝ, ∀ᶠ L : ℝ in atTop, Accuracy F z d (A * exp (-μ*L)) (Set.Icc L (K*L))

def pref (d : ℕ) := 8 * degree d * d.factorial

lemma pref_pos (d : ℕ) : 0 < pref d := by
  have a := one_pos.trans_le (degree_one d)
  have b := Nat.factorial_pos d
  unfold pref
  positivity

lemma loss_rate (hd : 0 < d) (hT : 0 < T) (e : R ≤ side T (n+1)) :
    8*lossAt d n ≤ pref d * exp (-(speed d/(2*T))*R) := by
  have p := speed_pos hd
  have u : -speed d * 2^n ≤ -(speed d/(2*T))*R := by
    refine le_trans ?_ (mul_le_mul_of_nonpos_left e (by
      exact neg_nonpos.mpr (by positivity : 0 ≤ speed d / (2*T))))
    rw [side_succ,side]
    exact le_of_eq (by field_simp)
  rw [show 8*lossAt d n = pref d * exp (-speed d * 2^n) by unfold lossAt pref decay; ring]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr u) (pref_pos d).le

lemma from_dyadic (hT : 0 < T) (hd : 0 < d) (k : 1 ≤ K)
    (l : ∀ᶠ n in atTop, Accuracy F z d (8*lossAt d n) (slab T (2*K) n)) :
    ∀ᶠ L : ℝ in atTop, Accuracy F z d (pref d * exp (-(speed d/(2*T))*L)) (Set.Icc L (K*L)) := by
  obtain ⟨N,u⟩ := eventually_atTop.1 l
  filter_upwards [eventually_ge_atTop (side T N)] with L a
  have v : T ≤ L := by simpa [side] using (side_mono hT (Nat.zero_le N)).trans a
  obtain ⟨n,b,e⟩ := exists_nat_pow_near ((one_le_div hT).mpr v) (by norm_num : (1:ℝ) < 2)
  have p : L < side T (n+1) := (div_lt_iff₀ hT).mp e
  have g : N ≤ n := by
    by_contra! w
    exact p.not_ge ((side_mono hT w).trans a)
  have i : Set.Icc L (K*L) ⊆ slab T (2*K) n := by
    apply Set.Icc_subset_Icc ((le_div_iff₀ hT).mp b)
    refine (mul_le_mul_of_nonneg_left p.le (zero_le_one.trans k)).trans_eq ?_
    rw [side_succ]; ring
  have q := (u n g).weaken (loss_rate hd hT p.le)
  exact fun _ c _ f _ j => q _ (i c) _ (i f) _ (i j)

theorem Uniform.fast (l : Uniform F z (log d)) (hd : 0 < d) (a : Trace F) :
    ∃ μ : ℝ, 0 < μ ∧ Fast F z d (pref d) μ := by
  obtain ⟨S⟩ := spectra a
  obtain ⟨T,p,h⟩ := l.restart hd S
  refine ⟨speed d/(2*T),div_pos (speed_pos hd) (by positivity),fun K => ?_⟩
  have k := le_max_right K 2
  have g := from_dyadic p hd (show 1 ≤ max K 2 by linarith)
    (h.exponential p hd l (by linarith))
  filter_upwards [eventually_gt_atTop 0,g] with L v u
  have i := Set.Icc_subset_Icc (le_refl L) (mul_le_mul_of_nonneg_right (le_max_left K 2) v.le)
  exact fun _ b _ c _ f => u _ (i b) _ (i c) _ (i f)

theorem Stable.fast (s : Stable F r) (a : Trace F) :
    ∃ (z : ℝ) (d : ℕ) (μ : ℝ), 0 < d ∧ d ≤ r ∧ 0 < μ ∧ Uniform F z (log d) ∧
      Fast F z d (pref d) μ := by
  obtain ⟨z,d,i,j,l⟩ := s
  obtain ⟨μ,p,h⟩ := l.fast i a
  exact ⟨z,d,μ,i,j,p,l,h⟩

end LimitRank

end Exterior
end YMCS.Five
end
