import ShellCost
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

theorem peel (P : Series J) (h : ∀ i, |u i| ≤ 1) (p : J → Site M × Axis)
    (x : Site M) (K : ℕ) :
    evaluateReal P u - (∑ j ∈ range K, selected P u p x (fun b => b = j)) =
      selected P u p x (fun b => K ≤ b) := by
  induction K with
  | zero => simp [selected,evaluateReal]
  | succ K ih =>
    rw [sum_range_succ,← sub_sub,ih]
    unfold selected
    rw [← (select_sum P h p x (fun b => K ≤ b)).tsum_sub
      (select_sum P h p x (fun b => b = K))]
    refine tsum_congr fun m => ?_
    split_ifs <;> first | omega | simp

theorem shell_tail (a : 0 ≤ μ) (h : ∀ i, |u i| ≤ 1)
    (c : YMCS.SpatialCost.cost (weight p x a) P ≤ C) :
    ‖selected P u p x (fun b => K ≤ b)‖ ≤ exp (-(μ*K))*C := by
  have z (m) (_ : K ≤ band p x m) :
      ‖YMCS.SeriesGradient.term P m u‖ ≤ ‖entry m P‖ * 1 := by
    rw [YMCS.SeriesGradient.term,norm_mul,mul_one,norm_prod]
    exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
      (fun i _ => by simpa using h i.1))
  simpa using select_cost a (fun b => K ≤ b) (fun _ v => v) zero_le_one z c

theorem shell_inner (a : 0 ≤ μ) (h : ∀ i, |u i| ≤ 1)
    (z : ∀ m, entry m P ≠ 0 → 2 ≤ deg m)
    (c : YMCS.SpatialCost.cost (weight p x a) P ≤ C)
    (v : 0 ≤ L) (k : ∀ i, inner x (K+1) (p i).1 → |u i| ≤ L) :
    ‖selected P u p x (fun b => b = K)‖ ≤ exp (-(μ*K))*C*L^2 := by
  refine select_cost a _ (fun _ t => le_of_eq (Eq.symm t)) (sq_nonneg _) ?_ c
  intro m d
  by_cases t : entry m P = 0
  · simp [YMCS.SeriesGradient.term,t]
  apply quadratic h (z m t) v
  intro i b
  apply k
  rw [← d]
  exact band_inside b
end Fold

end
end YMCS.Torus.Vacuum.Forest
