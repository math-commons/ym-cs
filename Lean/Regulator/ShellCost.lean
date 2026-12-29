import ShellMonomials
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold
variable {w : ℕ → ℝ} {x : Site M} {f : Field M → ℂ}

open YMCS.AbsoluteComposition YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Degrees
open Real Metric YMCS.Ward.Path
variable {J : Type} {p : J → Site M × Axis} {u : J → ℝ} {L C G μ : ℝ}
variable {P : Series J} {m : J →₀ ℕ}

open YMCS.SeriesGradient

def selected (P : Series J) (u : J → ℝ) (p : J → Site M × Axis) (x : Site M)
    (Q : ℕ → Prop) :=
  ∑' m, if Q (band p x m) then YMCS.SeriesGradient.term P m u else 0

def weight (p : J → Site M × Axis) (x : Site M) (h : 0 ≤ μ) :=
  YMCS.RowSubstitution.w (fun i => locate (p i).1) h {locate x}

theorem select_cost {D : ℝ} (a : 0 ≤ μ) (Q : ℕ → Prop) (k : ∀ i, Q i → K ≤ i)
    (d : 0 ≤ D) (z : ∀ m, Q (band p x m) →
      ‖YMCS.SeriesGradient.term P m u‖ ≤ ‖entry m P‖ * D)
    (c : YMCS.SpatialCost.cost (weight p x a) P ≤ C) :
    ‖selected P u p x Q‖ ≤ exp (-(μ*K))*C*D := by
  let e := exp (-(μ*K))
  let F := fun m => (weight p x a).val m * ‖entry m P‖
  have b : Summable F := YMCS.SpatialCost.converges _ _
  have n (m : J →₀ ℕ) (v : Q (band p x m)) :
      ‖entry m P‖ ≤ e*F m := by
    have g : (K:ℝ) ≤ diamAt p x m :=
      (Nat.cast_le.mpr (k _ v)).trans (Nat.floor_le diam_nonneg)
    have r : 1 ≤ e * (weight p x a).val m := by
      change 1 ≤ exp _ * exp (μ * diamAt p x m)
      rw [← exp_add,one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left g a]
    unfold F
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) r
  have m := ((b.mul_left e).mul_right D).hasSum
  refine (tsum_of_norm_bounded m ?_).trans ?_
  · intro i
    split
    next g => exact (z i g).trans (mul_le_mul_of_nonneg_right (n i g) d)
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg
        (YMCS.SpatialCost.pos _ _) (norm_nonneg _))) d
  · change (∑' i, e*F i*D) ≤ _
    rw [tsum_mul_right,tsum_mul_left]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c (exp_pos _).le) d

lemma select_sum (P : Series J) (h : ∀ i, |u i| ≤ 1) (p : J → Site M × Axis) (x : Site M)
    (Q : ℕ → Prop) : Summable (fun m =>
      if Q (band p x m) then YMCS.SeriesGradient.term P m u else 0) :=
  (sum_terms P u h).indicator {m | Q (band p x m)}
end Fold

end
end YMCS.Torus.Vacuum.Forest
