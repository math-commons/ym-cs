import LevelSlopeRelative
/-!
# Loss per independent mode in physical units
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Slope
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Level.Noise
open YMCS.Contour YMCS.LatticePaths
open Comparison.Window Spread Quantity
variable {ε b : ℝ}
variable {l : ℕ+} {M : Shape} {W : Comparison.Window l M}
  {β s r t δ a q h R ρ : ℝ} {G : Field (fine l M) → ℝ} {F : Field (fine l M) → ℂ}
  {I : Laws (fine l M)} {V : Field M} {Y : Field (fine l M)} {f : Frames (fine l M)}
  {A : Field (fine l M) → ℝ} {Z : Form (Slice.bare l M 1 A V Y)}
  {ν : Measure Colour.Triple} [ν.IsAddHaarMeasure]
open Vacuum.Angular
variable {P : Modes l M → ℂ} {X : Modes l M}
  {E : Branch l M β 1 A} {g : Frames M}
  {c : ℂ}
def debit (l : ℕ+) (M : Shape) (δ D β : ℝ) (k : ℕ) :=
  (Fintype.card (Free l M):ℝ) * (2+48*δ^2*D^2*k^2/((l.val:ℝ)*β))

theorem exact_loss (ht : 0 < t) (hb : 0 < β) (u : OutputUnits β l t) (D δ : ℝ) (k : ℕ) :
    Quantity.loss l M (2*(D*k/β)*(δ/t)) = debit l M δ D β k := by
  unfold Quantity.loss debit
  unfold OutputUnits at u
  rw [← u]
  field_simp
  ring

theorem log_bounds {B : ℝ} {w : ℂ} (a : Quantity.Within B w) :
    |(Complex.log w).re| ≤ B ∧ |(Complex.log w).im| ≤ Real.pi := by
  constructor
  · rw [Complex.log_re,abs_le]
    have p := norm_pos_iff.mpr a.nz
    exact ⟨(Real.le_log_iff_exp_le p).mpr a.1,(Real.log_le_iff_le_exp p).mpr a.2⟩
  · rw [Complex.log_im]
    exact Complex.abs_arg_le_pi _

#print axioms exact_loss
#print axioms log_bounds

end Slope

end YMCS.Level.PureGuard
