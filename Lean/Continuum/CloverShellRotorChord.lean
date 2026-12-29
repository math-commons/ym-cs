import CloverShellRotorCross
/-! The whole stationary clover has the same logarithmic scale as the tracked plaquettes. -/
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

lemma spread_chord (l : ℕ+) (v : flat r V) (x : Site (fine l M)) (i j : Axis) :
    op.d (face (spread l V) x i j) 1 ≤ √(2*r) := by
  rw [spread_face]
  split
  · exact Real.le_sqrt_of_sq_le ((show op.d (face V _ i j) 1 ^ 2 =
      2 * defect (face V (parent l M x) i j) from wilson_norm _).trans_le
        (mul_le_mul_of_nonneg_left (v _ _ _) zero_le_two))
  · rw [op.zero]; exact Real.sqrt_nonneg _

def cloverConstant (l : ℕ+) (C : ℝ) := (1+4*C*spreadCost l)*√2

theorem clover_log (a : 1 < B) (v : flat (radius B) V) (u : NearSpread U V C B)
    (x : Site (fine l M)) (i : Axis) (j k : Color) :
    ‖clover U x i j k‖ ≤ (cloverConstant l C * Real.log B) * (√B)⁻¹ := by
  refine clover_chord (fun y q z => (face_change u.2 y q z).trans
    ((add_le_add_left (spread_chord l v y q z) _).trans_eq ?_)) x i j k
  rw [free_exact,radius,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (Real.log_pos a).le,cloverConstant]
  ring

end
end YMCS.Torus.Vacuum.Comparison
