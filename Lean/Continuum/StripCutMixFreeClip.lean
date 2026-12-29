import StripCutMixFreeCompact
/-! Clip negative energy differences to zero. The endpoint mass controls the error linearly in separation over circumference. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Mixed

lemma clip_one (v : 0 < t) (a : 0 ≤ s) (u : s ≤ t) (d : ℝ) :
    exp (-s * max 0 d) ≤ exp (-s*d) ∧
    exp (-s*d) ≤ exp (-s * max 0 d) + (s/t) * exp (-t*d) := by
  have p : 0 ≤ s/t := div_nonneg a v.le
  refine ⟨exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_max_right _ _) (neg_nonpos.mpr a)),?_⟩
  rcases le_total 0 d with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_right (by positivity)
  rw [max_eq_left h,mul_zero,exp_zero]
  have q := sub_nonneg.mpr ((div_le_one v).mpr u)
  have w := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-t*d)) q p (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,exp_zero,mul_zero,zero_add,
    show s/t * (-t*d) = -s*d by field_simp] at w
  linarith

def cutGap (E : ℕ → ℝ) (i : ℕ × ℕ) := max 0 (E i.2 - E i.1)

lemma clip_series {A : ℕ × ℕ → ℝ} {E : ℕ → ℝ} (p : ∀ i, 0 ≤ A i)
    (v : 0 < t) (a : 0 ≤ s) (u : s ≤ t)
    (e : Summable A) (b : Summable (term A E t)) (m : ∑' i, term A E t i ≤ C) :
    let y := ∑' i, clipped A (cutGap E) s i
    y ≤ ∑' i, term A E s i ∧ (∑' i, term A E s i) ≤ y + s/t*C := by
  have l := clipped_series p e (fun i => le_max_left _ _) a (E := cutGap E)
  have h (i : ℕ × ℕ) : term A E s i ≤ clipped A (cutGap E) s i + s/t * term A E t i := by
    have q := mul_le_mul_of_nonneg_left (clip_one v a u (E i.2 - E i.1)).2 (p i)
    rw [mul_add,mul_left_comm (A i) (s/t)] at q
    exact q
  have j := l.hasSum.add (b.hasSum.mul_left (s/t))
  have z : Summable (term A E s) := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (p i) (exp_pos _).le) h j.summable
  exact ⟨hasSum_le (fun i => mul_le_mul_of_nonneg_left (clip_one v a u _).1 (p i)) l.hasSum z.hasSum,
    (hasSum_le h z.hasSum j).trans (by gcongr)⟩

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
