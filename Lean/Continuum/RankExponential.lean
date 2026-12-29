import RankContract
/-! Exponential convergence on dyadic strips of every fixed aspect ratio, via backward iteration to infinity. -/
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

variable {S : Spectrum F} {d : ℕ} {T : ℝ}

def slab (T K : ℝ) (n : ℕ) := Set.Icc (side T n) (K*side T n)

theorem Expanding.good (h : Expanding S d T) (hT : 0 < T) (hd : 0 < d)
    (l : Uniform F z (log d)) (k : 1 ≤ K) :
    ∀ᶠ n in atTop, Good S z d (lossAt d n) (slab T K n) := by
  have a := side_top hT
  have b := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)
  filter_upwards [a.eventually (l.pin hd S k), a.eventually (l.near hd K one_pos),
    b.eventually (eventually_ge_atTop K)] with n p q e
  have t := side_pos hT n
  have i : slab T K n ⊆ region T n := Set.Icc_subset_Icc le_rfl
    (mul_le_mul_of_nonneg_right e t.le)
  refine ⟨fun _ u => t.trans_le u.1,?_⟩
  intro s hs x hx y hy
  obtain ⟨v,m⟩ := p _ hs _ hx _ hy
  exact ⟨v,h.restore hT hd (i hs) (i hx) (i hy) m,(q _ hs _ hx _ hy).le⟩

lemma Accuracy.weaken {I : Set ℝ} (a : Accuracy F z d ε I) (w : ε ≤ δ) :
    Accuracy F z d δ I :=
  fun t ht x hx y hy => le_trans (a t ht x hx y hy) w

lemma contract_many (hT : 0 < T) (hd : 0 < d) (k : 4 ≤ K)
    (u : ∀ m ≥ n, Good S z d (lossAt d m) (slab T (64*K) m)) (j : ℕ) :
    Accuracy F z d ((1/2)^j+8*lossAt d n) (slab T K n) := by
  have p := side_pos hT n
  have d' := loss_pos d n
  induction j generalizing n with
  | zero =>
    have i : slab T K n ⊆ slab T (64*K) n :=
      Set.Icc_subset_Icc le_rfl (mul_le_mul_of_nonneg_right (by linarith) p.le)
    exact Accuracy.weaken (ε := 1) (fun _ a _ b _ c =>
      ((u n le_rfl).2 _ (i a) _ (i b) _ (i c)).2.2) (by rw [pow_zero]; linarith)
  | succ j ih =>
    have g : n ≤ n+6 := by omega
    have q := ih (n := n+6) (fun m v => u m (g.trans v)) (side_pos hT _) (loss_pos _ _)
    have e : side T (n+6) = 64*side T n := by rw [side_add]; norm_num
    unfold slab at q
    rw [e] at q
    refine ((u n le_rfl).shift p k q (by have := loss_pos d (n+6); positivity) d'.le).weaken ?_
    rw [pow_succ]
    linarith only [loss_anti hd g]

theorem Expanding.exponential (h : Expanding S d T) (hT : 0 < T) (hd : 0 < d)
    (l : Uniform F z (log d)) (k : 4 ≤ K) :
    ∀ᶠ n in atTop, Accuracy F z d (8*lossAt d n) (slab T K n) := by
  obtain ⟨N,u⟩ := eventually_atTop.1 (h.good hT hd l (show 1 ≤ 64*K by linarith))
  filter_upwards [eventually_ge_atTop N] with n b
  intro t ht x hx y hy
  have e := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).add_const (8*lossAt d n)
  rw [zero_add] at e
  exact ge_of_tendsto' e fun j =>
    contract_many hT hd k (fun m v => u m (b.trans v)) j t ht x hx y hy

end LimitRank

end Exterior
end YMCS.Five
end
