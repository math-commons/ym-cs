import RankInterval
/-! Control the unnormalized leading rates using three successive shortenings of the distant cube. -/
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

variable {S : Spectrum F} {T : ℝ}

lemma Expanding.shorten (h : Expanding S r T) (hT : 0 < T)
    (a : t ∈ region T n) (b : x ∈ region T n) (c : y ∈ region T n)
    (p : 0 ≤ C) (u : excess F z (far T n) x y ≤ C) :
    excess F z t x y ≤ C + log (degree r) := by
  refine (h.slope_upper hT a b c z).trans (add_le_add_left ?_ _)
  rcases le_total 0 (slopeAt S z x y) with d|d
  · exact (mul_le_mul_of_nonneg_right a.2 d).trans
      ((slope_lower S (far_pos hT n) (in_pos hT b) (in_pos hT c)).trans u)
  exact (mul_nonpos_of_nonneg_of_nonpos (in_pos hT a).le d).trans p

theorem Expanding.box_bound (h : Expanding S r T) (hT : 0 < T) (w : Bulk F r T z)
    (a : t ∈ region T n) (b : x ∈ region T n) (c : y ∈ region T n) :
    excess F z t x y ≤ 5*log (degree r) := by
  have d := far_in hT n
  have p := far_pos hT n
  have q := log_degree r
  have v : excess F z (far T n) (far T n) (far T n) ≤ 2*log (degree r) := by
    rw [far_eq]; exact (w _).2
  have i := h.shorten hT c d d (by linarith) v
  rw [excess_turn S.tr (in_pos hT c) p p] at i
  have j := h.shorten hT b c d (by linarith) i
  rw [excess_turn S.tr (in_pos hT b) (in_pos hT c) p] at j
  have k := h.shorten hT a b c (by linarith) j
  linarith only [k]

lemma Expanding.rate (h : Expanding S r T) (hT : 0 < T) (w : Bulk F r T z)
    (b : x ∈ region T n) (c : y ∈ region T n) :
    slopeAt S z x y ≤ 5*log (degree r)/far T n := by
  rw [le_div_iff₀ (far_pos hT n),mul_comm]
  exact (slope_lower S (far_pos hT n) (in_pos hT b) (in_pos hT c)).trans
    (h.box_bound hT w (far_in hT n) b c)

lemma excess_change (S : Spectrum F) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) (u : t ≤ s) :
    excess F z s x y - excess F z t x y ≤ (s-t)*slopeAt S z x y := by
  unfold excess slopeAt
  linarith only [log_mass_anti (S.heat x y hx hy) ht u]

theorem Expanding.line (h : Expanding S r T) (hT : 0 < T) (w : Bulk F r T z)
    (a : t ∈ region T n) (b : x ∈ region T n) (c : y ∈ region T n)
    (u : t ≤ s) (v : s ≤ K * side T n) :
    excess F z s x y - excess F z t x y ≤ K * (5*log (degree r)) / (2:ℝ)^(n+1) := by
  have p := in_pos hT a
  have d := side_pos hT n
  refine (excess_change S p (in_pos hT b) (in_pos hT c) u).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.rate hT w b c) (sub_nonneg.mpr u)).trans ?_
  have l := mul_le_mul_of_nonneg_right (show s-t ≤ K*side T n by linarith)
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (log_degree r)) (far_pos hT n).le)
  refine l.trans_eq ?_
  unfold far
  field_simp

end LimitRank

end Exterior
end YMCS.Five
end
