import JacobianMatrix
import FrozenRows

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

variable {S : (I ⊕ J) → Series J} {ε : ℝ}

theorem vary_matrix (a : Rows p (Sum.elim p q) h d N)
    (b : Rows (Sum.elim p q) q h (1/2) T)
    (k : ∀ i, S i = T i ∨ cost (w q h {Sum.elim p q i}) (S i) ≤ 1/4)
    (c : Rows (Sum.elim p q) q h ε (S-T)) (e : 0 ≤ ε) :
    KernelRows.Rows (actual p q h) (matrix N S - matrix N T) (d*(4*ε)) := by
  intro i
  let z := Sum.elim p q
  let A := fun j => cost (w z h {p i,z j}) (row (N i) j)
  have m : (∑ j, A (Sum.inl j)) ≤ ∑ j, A j := by
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => SpatialCost.nonneg _ _))
  have f := m.trans ((limit (N i) z h (p i)).2.trans (a i))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right f (by positivity : 0 ≤ 4*ε))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [double_cost]
  let H := row (N i) (Sum.inl j)
  have t (v) : ((2:ℝ) • S) v = ((2:ℝ) • T) v ∨
      cost (w q h {z v}) (((2:ℝ) • S) v) ≤ 1/2 := by
    rcases k v with g|g
    · left; simp only [Pi.smul_apply,g]
    right
    rw [Pi.smul_apply,scaleCost,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)
  have u (v) : cost (w q h {z v}) (((2:ℝ) • S) v - ((2:ℝ) • T) v) ≤ 2*ε := by
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,scaleCost,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (c v) (by norm_num)
  have r₀ := partial_variation q h id {p i,p j} slots (here z)
    (fun m => entry m H) (fun _ l => ((2:ℝ) • T) l.1) (fun _ l => ((2:ℝ) • S) l.1)
    (fun _ _ => le_rfl) h (by norm_num : (1:ℝ)/2 < 1) (by positivity : 0 ≤ 2*ε)
    (fun _ l _ => t l.1) (fun _ l _ => twice p q h b l.1) (fun _ l _ => u l.1)
    (paid z h {p i,p j} H)
  rw [Set.image_id,show 2*ε/(1-1/2) = 4*ε by ring] at r₀
  exact r₀

end
end YMCS.Jacobian
