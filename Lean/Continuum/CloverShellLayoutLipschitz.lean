import CloverShellLayoutDirection
/-! Uniform Lipschitz control in a physical period, including both signs of the change and all labels. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

theorem one_period (k : ℤ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ p, ‖armMean S A E k p q - armMean T A E k p q‖ ≤ K*armDistance S T q := by
  obtain ⟨C,c,u⟩ := lengthen S T A E k
  obtain ⟨D,d,v⟩ := lengthen T S A E k
  refine ⟨max C D,lt_max_of_lt_left c,?_⟩
  filter_upwards [u,v] with q z w p
  rcases le_total (S.len q) (T.len q) with a|a
  · exact (z a p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (armDist_pos _ _ _))
  rw [norm_sub_rev,show armDistance S T q = armDistance T S q from abs_sub_comm _ _]
  exact (w a p).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (armDist_pos _ _ _))

lemma cycle_dimension (s a b : ℕ) : dim s a b ∘ cyc = dim a b s := by
  funext j
  fin_cases j <;> rfl

lemma arm_cycle (k : ℤ) (j : Axis) (q : Mesh 1) :
    armMean S A E k (diag (cyc j)) q = armMean A E S k (diag j) q := by
  unfold armMean
  have e := diag_cycle (N:=dim (S.len q) (A.len q) (E.len q)) (beta 1 q.a) k j
  rw [cycle_dimension] at e
  exact e.symm

end Unpaired

end YMCS.Marked.Shell
end
