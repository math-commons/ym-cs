import CloverShellTangentDecay
/-! Bound the stationary clover entries by the largest sine of an oriented leaf. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open scoped Matrix.Norms.L2Operator
variable {N : Shape} {Y : Field N} {p : ℝ}

lemma clover_entries (x : Site N) (i : Axis)
    (h : ∀ s t, ‖leafSine (leaf Y x (i+1) (i+2) s t)‖ ≤ 2*p) (j k : Color) :
    ‖clover Y x i j k‖ ≤ p := by
  apply (YMCS.Marked.Shell.Unpaired.entry_op (clover Y x i) j k).trans
  rw [clover,norm_smul]
  have a (s : Bool) := (norm_sum_le _ _).trans (sum_le_sum fun t (_ : t ∈ univ) => h s t)
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun s (_ : s ∈ univ) => a s)) (norm_nonneg _)).trans_eq ?_
  simp
  ring

end
end YMCS.Torus.Vacuum.Comparison
