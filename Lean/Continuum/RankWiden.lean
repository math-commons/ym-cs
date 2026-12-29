import RankReach
/-! Uniform enlargement of a square of arbitrary width at one fixed time. -/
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

variable {m : ℕ} (S : Spectrum F)

def patch (r : ℕ) (t K ε : ℝ) :=
  ∀ x ∈ Set.Icc 1 (2*K), ∀ y ∈ Set.Icc 1 (2*K), S.value r t x y ≤ ε

lemma inside (hk : degree r ≤ K) (hm : 0 < m) (h : m ≤ r+1) :
    (m:ℝ) ∈ Set.Icc 1 (2*K) :=
  ⟨(Spectrum.multiple hm h).1,(Spectrum.multiple hm h).2.trans (by linarith)⟩

lemma row_reach (hk : degree r ≤ K) (ht : 0 < t) (hy : 0 < y) (hr : 0 < r)
    (he : 0 ≤ ε) (e : cost r * ε < 1)
    (a : ∀ m ∈ Set.Icc 1 (2*K), S.value r t y m ≤ ε)
    (b : ∀ m ∈ Set.Icc 1 (2*K), S.value r t m y ≤ ε)
    (hx : x ∈ Set.Icc 1 (4*K)) : S.value r t x y ≤ cost r * ε := by
  have v := reach (S.cutX ht hy) hk (s := x) hr he e
  simp only [Spectrum.cutX,unit_time] at v
  exact v (fun m u l => a _ (inside hk u l)) b hx

lemma col_reach (hk : degree r ≤ K) (ht : 0 < t) (hx : 0 < x) (hr : 0 < r)
    (he : 0 ≤ ε) (e : cost r * ε < 1)
    (a : ∀ m ∈ Set.Icc 1 (2*K), S.value r t m x ≤ ε)
    (b : ∀ m ∈ Set.Icc 1 (2*K), S.value r t x m ≤ ε)
    (hy : y ∈ Set.Icc 1 (4*K)) : S.value r t x y ≤ cost r * ε := by
  have v := reach (S.cutY ht hx) hk (s := y) hr he e
  simp only [Spectrum.cutY,unit_time] at v
  exact v (fun m u l => a _ (inside hk u l)) b hy

lemma widen (hk : degree r ≤ K) (hr : 0 < r) (ht : 0 < t) (he : 0 ≤ ε)
    (e : cost r * (cost r * ε) < 1) (h : patch S r t K ε)
    (hx : x ∈ Set.Icc 1 (4*K)) (hy : y ∈ Set.Icc 1 (4*K)) :
    S.value r t x y ≤ cost r * (cost r * ε) := by
  have u := mul_nonneg (cost_pos r).le he
  have a := lt_of_le_of_lt (le_mul_of_one_le_left u (cost_one r)) e
  apply row_reach S hk ht (one_pos.trans_le hy.1) hr u e _ _ hx
  · intro z hz
    exact row_reach S hk ht (one_pos.trans_le hz.1) hr he a (h z hz)
      (fun i j => h i j z hz) hy
  intro z hz
  exact col_reach S hk ht (one_pos.trans_le hz.1) hr he a
    (fun i j => h i j z hz) (h z hz) hy

lemma grow_once (hk : degree r ≤ K) (hr : 0 < r) (ht : 0 < t) (he : 0 ≤ ε)
    (e : cost r * (cost r * ε) < 1) (h : patch S r t K ε) :
    patch S r t (2*K) (cost r * (cost r * ε)) := by
  unfold patch
  rw [show 2*(2*K) = 4*K by ring]
  exact fun _ hx _ hy => widen S hk hr ht he e h hx hy

end LimitRank

end Exterior
end YMCS.Five
end
