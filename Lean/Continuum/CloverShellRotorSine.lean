import CloverShellRotorLeaves
/-! The signed leaf difference costs at most twice the chord of its face. -/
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
open Forest ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.Marked.Shell.MarkFlow (radius radius_nn)
variable {N : Shape} {Y : Field N} {p C B : ℝ}

lemma sine_chord (g : SU) : ‖leafSine g‖ ≤ 2*op.d g 1 := by
  have e : op.d 1 g⁻¹ = op.d g 1 := by
    rw [← op.left g 1 g⁻¹,mul_one,mul_inv_cancel]
  change op.d g g⁻¹ ≤ _
  exact (op.triangle _ 1 _).trans_eq (by rw [e,two_mul])

lemma conjugate_chord (u g : SU) : op.d (u*g*u⁻¹) 1 = op.d g 1 := by
  rw [← op.right u (u*g*u⁻¹) 1,mul_assoc,inv_mul_cancel,mul_one,one_mul,
    ← op.left u g 1,mul_one]

theorem clover_chord (h : ∀ x i j, op.d (face Y x i j) 1 ≤ p)
    (x : Site N) (i : Axis) (j k : Color) : ‖clover Y x i j k‖ ≤ p := by
  refine clover_entries x i (fun s t => (sine_chord _).trans ?_) j k
  unfold leaf
  dsimp only
  rw [conjugate_chord]
  exact mul_le_mul_of_nonneg_left (h _ _ _) zero_le_two

end
end YMCS.Torus.Vacuum.Comparison
