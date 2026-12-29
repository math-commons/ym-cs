import JacobianMatrix
open Filter Finset Topology
open scoped Classical
namespace YMCS.Jacobian
open SeriesGradient
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation
open ImplicitRows
variable {I J Y : Type} [Fintype I] [Fintype J]
    [PseudoMetricSpace Y] [Finite Y] (p : I → Y) (q : J → Y) {r d : ℝ} (h : 0 ≤ r)
  {N : I → Series (I ⊕ J)} {T : (I ⊕ J) → Series J}


theorem uniform [DecidableEq I] [Nonempty I]
    (a : Rows p (Sum.elim p q) h d N)
    (t : Rows (Sum.elim p q) q h (1/2) T) (lo : 0 ≤ d) (hi : d ≤ 1/4) :
    KernelRows.Rows (actual p q h) (TraceSeries.logs (matrix N T)) (2*d) ∧
    (∃ R, R * (1 - matrix N T) = 1 ∧ (1 - matrix N T) * R = 1 ∧
      KernelRows.Rows (actual p q h) R 2) ∧
    ∀ v : Value (J →₀ ℕ), Complex.exp (-evaluate v (TraceSeries.logs (matrix N T)).trace) =
      (1 - (matrix N T).map (evaluate v)).det := by
  have b := matrix_bound p q h a t
  exact ⟨(TraceSeries.sum_log b lo hi).2,TraceSeries.resolvent_rows b lo hi,
    fun v => TraceSeries.log_det v b lo hi⟩

end
end YMCS.Jacobian
