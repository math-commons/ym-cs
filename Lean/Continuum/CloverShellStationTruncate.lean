import CloverShellStationSquare
/-! Center the frame only in the selected logarithmic neighborhood. The full torus still has small links across the truncation boundary. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.Marked.Shell.MarkFlow (radius radius_zero radius_nn coreCut)
variable {U : Field (fine l M)} {V : Field M} {δ ε : ℝ}
open YMCS.Ward.Path (offset close changes unchanged)
variable {o x y : Site M} {i : Axis}
open YMCS.Ward.Path (actualGrid locate)
local notation "δ₁" => Prediction.d

def truncated (V : Field M) (o : Site M) (R : ℝ) : Frames M :=
  fun x => if separation x o ≤ R then centeredFrame V o x else 1

lemma truncated_gap (b : 0 ≤ R) (a : 0 ≤ s) (h : Small s V) (o x : Site M) :
    op.d (truncated V o R x) 1 ≤ R*s := by
  unfold truncated
  split
  · next v =>
    exact (Squares.path_near (fun i => (h i).le) o (shortWord o x)).trans
      (mul_le_mul_of_nonneg_right ((short_dist o x).trans_le v) a)
  rw [op.zero]
  exact mul_nonneg b a

lemma truncated_small (o : Site M) (b : 0 ≤ R) (a : 0 ≤ s) (h : Small s V)
    (p : (2*R+1)*s < t) : Small t (rotate (truncated V o R) V) := by
  intro e
  have i := truncated_gap b a h o
  have u : op.d ((truncated V o R (Torus.step e.1 e.2))⁻¹) 1 ≤ R*s := by
    rw [Slice.Continuation.inverse_small]
    exact i _
  exact (Squares.near_mul (Squares.near_mul (i _) (h e).le) u).trans_lt (by linarith only [p])

lemma truncated_inside (h : close o x i) (v : separation x o + 1 ≤ R) (f : flat r V) :
    op.d (rotate (truncated V o R) V (x,i)) 1 ≤ (2*(separation x o + 1))^2 * √(2*r) := by
  change op.d (truncated V o R x * V (x,i) * (truncated V o R (x+Prediction.d M i))⁻¹) 1 ≤ _
  rw [← op.right (truncated V o R (x+Prediction.d M i)),mul_assoc,inv_mul_cancel,mul_one,one_mul]
  unfold truncated
  rw [if_pos ((step_gap _ _ _).trans v),if_pos (by linarith only [v] : separation x o ≤ R)]
  exact short_error h f

end
end YMCS.Torus.Vacuum.Forest
