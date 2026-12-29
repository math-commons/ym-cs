import RankCubes
/-! A common limit on all compact sets of positive shapes, with the cutoff already removed. -/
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

variable {S : Spectrum F} {T A : ℝ}

def strip (T : ℝ) (n j : ℕ) := Set.Icc (side T n) (side T (n+j))

lemma side_mono (hT : 0 < T) : Monotone (side T) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [side_succ]
  linarith [side_pos hT n]

lemma strip_region (hT : 0 < T) (k : j ≤ n) (a : t ∈ strip T n j) :
    t ∈ region T n := by
  refine ⟨a.1,a.2.trans ?_⟩
  rw [far_eq]
  exact side_mono hT (by omega)

lemma side_add (T : ℝ) (n j : ℕ) : side T (n+j) = (2:ℝ)^j * side T n := by
  rw [add_comm,side,side,pow_add,mul_assoc]

lemma Expanding.squeeze (h : Expanding S r T) (hT : 0 < T) (w : Bulk F r T z)
    (k : j ≤ n) (a : t ∈ strip T n j) (b : x ∈ strip T n j) (c : y ∈ strip T n j) :
    excess F z t x y ∈ Set.Icc (cube F z T (n+j) - drift r (2^j) n)
      (cube F z T n + drift r (2^j) n) := by
  have p := strip_region hT k a
  have q := strip_region hT k b
  have d := strip_region hT k c
  have m := near_in hT n
  have v : side T (n+j) ∈ region T n := strip_region hT k ⟨a.1.trans a.2,le_rfl⟩
  have u := (side_add T n j).le
  have i := h.compare hT w m m m p q d a.1 b.1 c.1 (a.2.trans u) (b.2.trans u) (c.2.trans u)
  have l := h.compare hT w p q d v v v a.2 b.2 c.2 u u u
  unfold cube
  exact ⟨by linarith only [l],by linarith only [i]⟩

theorem Expanding.uniform_dyadic (h : Expanding S r T) (hT : 0 < T) (w : Bulk F r T z)
    (l : Tendsto (cube F z T) atTop (𝓝 A)) (j : ℕ) (e : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ strip T n j, ∀ x ∈ strip T n j, ∀ y ∈ strip T n j,
      |excess F z t x y - A| < ε := by
  have q := drift_zero r (2^j)
  have u := (l.comp (tendsto_add_atTop_nat j)).sub q
  have v := l.add q
  rw [sub_zero] at u
  rw [add_zero] at v
  filter_upwards [eventually_ge_atTop j,u.eventually (lt_mem_nhds (by linarith : A-ε < A)),
    v.eventually (gt_mem_nhds (by linarith : A < A+ε))] with n k a b
  intro t ht x hx y hy
  have m := h.squeeze hT w k ht hx hy
  exact abs_lt.mpr ⟨by linarith only [show A-ε < cube F z T (n+j) - drift r (2^j) n from a,m.1],
    by linarith only [show cube F z T n + drift r (2^j) n < A+ε from b,m.2]⟩

def Uniform (F : Box) (z A : ℝ) :=
  ∀ K : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
    ∀ t ∈ Set.Icc L (K*L), ∀ x ∈ Set.Icc L (K*L), ∀ y ∈ Set.Icc L (K*L),
      |excess F z t x y - A| < ε

lemma cover (hT : 0 < T) (i : 0 ≤ K) (g : 2*K ≤ 2^j)
    (d : side T n ≤ R) (p : R ≤ side T (n+1)) : Set.Icc R (K*R) ⊆ strip T n j := by
  intro x hx
  refine ⟨d.trans hx.1,hx.2.trans ((mul_le_mul_of_nonneg_left p i).trans ?_)⟩
  rw [side_add T n j,side_succ,← mul_assoc,mul_comm K]
  exact mul_le_mul_of_nonneg_right g (side_pos hT n).le

theorem Expanding.uniform (h : Expanding S r T) (hT : 0 < T) (w : Bulk F r T z)
    (l : Tendsto (cube F z T) atTop (𝓝 A)) : Uniform F z A := by
  intro K ε e
  obtain ⟨j,g⟩ := pow_unbounded_of_one_lt (2*max K 0) (by norm_num : (1:ℝ) < 2)
  obtain ⟨N,u⟩ := eventually_atTop.1 (h.uniform_dyadic hT w l j e)
  filter_upwards [eventually_ge_atTop (side T N)] with L d
  have v : T ≤ L := by simpa [side] using (side_mono hT (Nat.zero_le N)).trans d
  obtain ⟨n,a,b⟩ := exists_nat_pow_near ((one_le_div hT).mpr v) (by norm_num : (1:ℝ) < 2)
  have p : L < side T (n+1) := (div_lt_iff₀ hT).mp b
  have k : N ≤ n := by
    by_contra! z
    exact p.not_ge ((side_mono hT z).trans d)
  have q := cover hT (le_max_right K 0) g.le (R := L) ((le_div_iff₀ hT).mp a) p.le
  have m : Set.Icc L (K*L) ⊆ strip T n j :=
    (Set.Icc_subset_Icc le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (hT.trans_le v).le)).trans q
  exact fun t ht x hx y hy => u n k t (m ht) x (m hx) y (m hy)

end LimitRank

end Exterior
end YMCS.Five
end
