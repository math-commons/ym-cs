import PartialRead

open Filter Finset Topology
open scoped Classical
namespace YMCS.SeriesGradient
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation
variable {J : Type} [Fintype J] (F : Series J) (m : J →₀ ℕ) (i : J)
  (u : J → ℝ)

variable {I : Type} [Fintype I] (L : I → Series J)

def total (v : J → ℝ) := ∑ j, evaluateReal (L j) v

theorem total_read (h : ∀ i, |u i| ≤ 1) :
    HasFDerivAt (total L)
      (∑ j, fderiv ℝ (evaluateReal (L j)) ((1/4:ℝ) • u)) ((1/4:ℝ) • u) :=
  HasFDerivAt.fun_sum fun j _ => (derivative (L j) _ (quarter u h)).differentiableAt.hasFDerivAt

def marked (i : J) := ∑ j, partialRow (L j) i

theorem marked_read (h : ∀ i, |u i| ≤ 1) :
    evaluate (unitPoint u h) (marked L i) =
      fderiv ℝ (total L) ((1/4:ℝ) • u) (Pi.single i 1) := by
  rw [marked,(total_read u L h).fderiv,map_sum,_root_.sum_apply]
  exact sum_congr rfl fun j _ => partial_read (L j) i u h

omit [Fintype J] in
theorem marked_price {Y : Type} [PseudoMetricSpace Y] [Finite Y] (q : J → Y) {r : ℝ}
    (h : 0 ≤ r) (a : I → Y) :
    cost (w q h {q i}) (marked L i) ≤ ∑ j, Real.exp (-r * dist (q i) (a j)) *
      cost (w q (add_nonneg h h) {a j}) (L j) :=
  (sumCost _ _ _).trans (sum_le_sum fun j _ => (partial_bound _ i q h (a j)).2)

end
end YMCS.SeriesGradient
