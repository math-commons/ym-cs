import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Bounded left inverses on a fixed finite index type. The argument
also handles the empty index type. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped Classical
namespace YMCS.Depth
variable {I : Type} [Fintype I] [DecidableEq I]

def Left (A B : I → I → ℝ) :=
  ∀ i j, (∑ k, B i k * A k j) = if i = j then 1 else 0

lemma Left.one {A B : I → I → ℝ} (b : Left A B) :
    Matrix.of B * Matrix.of A = 1 := by
  ext i j
  simpa only [Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply] using b i j

theorem inverse_limit {a b : ℕ → I → I → ℝ} {A : I → I → ℝ}
    (z : Tendsto a atTop (𝓝 A)) (h : ∀ i, Left (a i) (b i))
    {K : ℝ} (k : 0 ≤ K) (w : ∀ n i j, ‖b n i j‖ ≤ K) :
    Tendsto b atTop (𝓝 (fun i j => (Matrix.of A)⁻¹ i j)) := by
  have r (n) : b n ∈ Metric.closedBall 0 K := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg k).mpr fun i => (pi_norm_le_iff_of_nonneg k).mpr (w n i)
  by_contra bad
  rw [Metric.tendsto_nhds] at bad
  push Not at bad
  obtain ⟨ε,e,f⟩ := bad
  obtain ⟨j,y,u⟩ := exists_seq_forall_of_frequently f
  obtain ⟨B,_,φ,q,v⟩ := (isCompact_closedBall _ _).tendsto_subseq (fun n => r (j n))
  have t := z.comp (y.comp q.tendsto_atTop)
  have g : Left A B := by
    intro i m
    have l : Tendsto (fun n => ∑ o, b (j (φ n)) i o * a (j (φ n)) o m)
        atTop (𝓝 (∑ o, B i o * A o m)) :=
      tendsto_finsetSum _ fun o _ =>
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp v i) o).mul
          (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp t o) m)
    exact tendsto_nhds_unique (l.congr fun n => h _ i m) tendsto_const_nhds
  have eq : B = fun i j => (Matrix.of A)⁻¹ i j := by
    rw [Matrix.inv_eq_left_inv g.one]
    rfl
  rw [eq] at v
  obtain ⟨i,d⟩ := (Metric.tendsto_nhds.mp v ε e).exists
  exact (u (φ i)).not_gt d

end YMCS.Depth
