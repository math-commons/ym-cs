import StationaryRead

open Filter Finset Topology
open scoped Classical NNReal
namespace YMCS.ImplicitRows
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution Evaluation
variable {I J Y : Type} [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) (q : J → Y) {r : ℝ} (hr : 0 ≤ r)
    (A : I → Series J) (N : I → Series (I ⊕ J)) (T : J → Series J)

open Metric
theorem shift (x y : Y) (F : Series J) :
    cost (w q hr {x}) F ≤ Real.exp (r * dist x y) * cost (w q hr {y}) F := by
  rw [cost,cost,← tsum_mul_left]
  refine (SpatialCost.converges _ _).tsum_le_tsum ?_
    ((SpatialCost.converges _ _).mul_left _)
  intro m
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change Real.exp (r * diam ({x} ∪ q '' (m.support : Set J))) ≤ Real.exp _ * Real.exp _
  rw [← Real.exp_add,← mul_add,Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ hr
  rw [← diam_pair]
  have v : ({x} : Set Y) ∪ q '' (m.support : Set J) ⊆
      ({x,y} : Set Y) ∪ ({y} ∪ q '' (m.support : Set J)) := by
    rintro z (rfl|hz)
    · exact Or.inl (Or.inl rfl)
    exact Or.inr (Or.inr hz)
  exact (diam_mono v (Set.toFinite _).isBounded).trans
    (diam_union' ⟨y,Or.inr rfl,Or.inl rfl⟩)

end
end YMCS.ImplicitRows
