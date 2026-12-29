import RankSlope
/-! Adding a summable geometric correction gives a decreasing sequence of dyadic cube residuals. -/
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

variable {S : Spectrum F} {T u v : ℝ}

def drift (r : ℕ) (K : ℝ) (n : ℕ) := K*(15*log (degree r))/(2:ℝ)^(n+1)

theorem Expanding.compare (h : Expanding S r T) (hT : 0 < T) (w : Bulk F r T z)
    (a : t ∈ region T n) (b : x ∈ region T n) (c : y ∈ region T n)
    (d : s ∈ region T n) (e : u ∈ region T n) (f : v ∈ region T n)
    (i : t ≤ s) (j : x ≤ u) (k : y ≤ v)
    (i' : s ≤ K*side T n) (j' : u ≤ K*side T n) (k' : v ≤ K*side T n) :
    excess F z s u v - excess F z t x y ≤ drift r K n := by
  have A := h.line hT w a b c i i'
  have B := h.line hT w c d b k k'
  have D := h.line hT w b f d j j'
  rw [excess_turn S.tr (in_pos hT d) (in_pos hT b) (in_pos hT c)] at A
  rw [excess_turn S.tr (in_pos hT f) (in_pos hT d) (in_pos hT b)] at B
  rw [excess_turn S.tr (in_pos hT e) (in_pos hT f) (in_pos hT d)] at D
  rw [show drift r K n = 3 * (K * (5*log (degree r)) / (2:ℝ)^(n+1)) by unfold drift; ring]
  linarith only [A,B,D]

def cube (F : Box) (z T : ℝ) (n : ℕ) :=
  excess F z (side T n) (side T n) (side T n)

lemma Expanding.advance (h : Expanding S r T) (hT : 0 < T) (w : Bulk F r T z) (n : ℕ) :
    cube F z T (n+1) - cube F z T n ≤ drift r 2 n := by
  have a := near_in hT n
  have i : side T n ≤ side T (n+1) := by rw [side_succ]; linarith [side_pos hT n]
  have j := (side_succ T n).le
  have b : side T (n+1) ∈ region T n := ⟨i,near_far hT n⟩
  exact h.compare hT w a a a b b b i i i j j j

lemma drift_zero (r : ℕ) (K : ℝ) : Tendsto (drift r K) atTop (𝓝 0) := by
  have a := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)
  exact tendsto_const_nhds.div_atTop a

lemma drift_step (r n : ℕ) : 2*drift r 2 (n+1) = drift r 2 n := by
  unfold drift
  rw [pow_succ (2:ℝ) (n+1)]
  ring

theorem Expanding.cube_limit (h : Expanding S r T) (hT : 0 < T) (w : Bulk F r T z) :
    ∃ A : ℝ, 0 ≤ A ∧ Tendsto (cube F z T) atTop (𝓝 A) := by
  let g (n : ℕ) := cube F z T n + 2*drift r 2 n
  have m : Antitone g := by
    apply antitone_nat_of_succ_le
    intro n
    unfold g
    linarith only [h.advance hT w n,drift_step r n]
  have v (n : ℕ) : 0 ≤ g n := by
    have q := log_degree r
    exact add_nonneg (w n).1 (by unfold drift; positivity)
  have a := tendsto_atTop_ciInf m (show BddBelow (Set.range g) from
    ⟨0, by rintro _ ⟨n,rfl⟩; exact v n⟩)
  refine ⟨⨅ i, g i,le_ciInf v,?_⟩
  simpa [g] using a.sub ((drift_zero r 2).const_mul 2)

end LimitRank

end Exterior
end YMCS.Five
end
