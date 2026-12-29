import RankFan
/-! Exponentially small exterior trace on spatial squares whose aspect ratios grow linearly with time. -/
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

def side (T : ℝ) (n : ℕ) := 2^n*T

def reachSet (r n : ℕ) := Set.Icc (1:ℝ) (2*(2^n*degree r))

def Expanding (S : Spectrum F) (r : ℕ) (T : ℝ) :=
  ∀ n : ℕ, patch S r (side T n) (2^n*degree r) (fuel r n)

variable {S : Spectrum F} {T : ℝ}

lemma side_pos (hT : 0 < T) (n : ℕ) : 0 < side T n := by unfold side; positivity
lemma side_succ (T : ℝ) (n : ℕ) : side T (n+1) = 2*side T n := by
  rw [side,side,pow_succ',mul_assoc]
lemma reach_pos (x' : x ∈ reachSet r n) : 0 < x := one_pos.trans_le x'.1
lemma reach_lower (r n : ℕ) : degree r ≤ 2^n*degree r :=
  le_mul_of_one_le_left (zero_le_one.trans (degree_one r)) (one_le_pow₀ (by norm_num))

lemma expanding_of_patch (hr : 0 < r) (hT : 0 < T)
    (h : patch S r T (degree r) (fuel r 0)) : Expanding S r T := by
  intro n
  induction n with
  | zero => simpa [side] using h
  | succ n ih =>
    rw [side_succ,pow_succ',mul_assoc]
    exact fan_step S (reach_lower _ _) hr (side_pos hT n) ih

theorem expanding (S : Spectrum F) (hr : 0 < r) (hm : 0 < M)
    (h : startTest F r 1 M) : ∃ N : ℕ, Expanding S r (2^N) := by
  obtain ⟨N,d⟩ := fuel_entry hr hm
  have i : S.test r 1 (allowance r M 1) := by
    intro x hx y hy
    exact h _ hx _ hy _ (S.heat _ _ (mul_pos (one_pos.trans_le hx.1) one_pos)
      (mul_pos (one_pos.trans_le hy.1) one_pos))
  have b := S.dyadic hr one_pos hm i N
  rw [mul_one] at b
  refine ⟨N,expanding_of_patch hr (by positivity) ?_⟩
  exact fun _ hx _ hy => (b _ hx _ hy).trans d

theorem Expanding.bounds (h : Expanding S r T) (hT : 0 < T)
    (a : x ∈ reachSet r n) (b : y ∈ reachSet r n) :
    let w := thermal (S.L (x*side T n) (y*side T n)) (side T n)
    mass w ≤ degree r ∧ (∑' j, w (j+r))^r ≤ (r.factorial:ℝ)*fuel r n := by
  have t := side_pos hT n
  have l := thermal_list (S.heat _ _ (mul_pos (reach_pos a) t) (mul_pos (reach_pos b) t)) t
  have d := h n x a y b
  have u : fuel r n < 1 := by simpa using fuel_small r n (Nat.zero_le 8)
  rw [degree_cast]
  exact ⟨mass_le l (by omega : 0 < r+1) (d.trans u.le),
    (tail_factorial l r).trans (mul_le_mul_of_nonneg_left d (by positivity))⟩

end LimitRank

end Exterior
end YMCS.Five
end
