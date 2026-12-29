import JacobianRows
import TraceEvaluation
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

omit [Fintype I] [Fintype J] in
lemma double_cost (i j : I) (F : Series J) :
    cost ((actual p q h).edge i j) F = cost (w q h {p i,p j}) F := by
  rw [cost,cost]
  apply tsum_congr
  intro m
  simp [actual,w,positions,Set.insert_union]

def matrix (N : I → Series (I ⊕ J)) (T : (I ⊕ J) → Series J) :
    Matrix I I (Series J) :=
  fun i j => subst (row (N i) (Sum.inl j)) ((2:ℝ) • T)

omit [Fintype I] [Fintype J] in
lemma twice (t : Rows (Sum.elim p q) q h (1/2) T) :
    Rows (Sum.elim p q) q h 1 ((2:ℝ) • T) := by
  intro i
  rw [Pi.smul_apply,scaleCost,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [t i]

theorem matrix_bound (a : Rows p (Sum.elim p q) h d N)
    (t : Rows (Sum.elim p q) q h (1/2) T) :
    KernelRows.Rows (actual p q h) (matrix N T) d := by
  intro i
  let b := Sum.elim p q
  let A := fun j => cost (w b h {p i,b j}) (row (N i) j)
  have e : (∑ j, A (Sum.inl j)) ≤ ∑ j, A j := by
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => SpatialCost.nonneg _ _))
  refine (sum_le_sum ?_).trans (e.trans ((limit (N i) b h (p i)).2.trans (a i)))
  intro j _
  rw [double_cost]
  have g := move q h b h {p i,p j} id (row (N i) (Sum.inl j)) ((2:ℝ) • T)
    (fun _ _ => le_rfl) (twice p q h t)
  rw [Set.image_id] at g
  exact g

end
end YMCS.Jacobian
