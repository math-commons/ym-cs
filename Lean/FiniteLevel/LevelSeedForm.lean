import LevelVertexBare
/-!
# The first selected action has the actual bare quadratic form
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Seed
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {l : ℕ+} {M : Shape} {β h δ t ε K J : ℝ} {k : ℕ} {P : Plan l 1}
  {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
  {G : Dens (fine l M)} {F : Dens M}
  {B : Branch l M β 1 A} {E : Branch l M β 1 (candidate 0 P.t β A G)}
  {V : Field M} {U : Field (fine l M)} {m H : ℝ}
theorem normalized (u : P.Has 0 (fine l M) β C A G) :
    normalizedAction β (candidate 0 P.t β A G) = Torus.energy := by
  unfold Plan.Has at u
  cases u with
  | first _ p _ =>
    funext Y
    simp only [normalizedAction,candidate,if_true]
    exact mul_div_cancel_left₀ _ p.ne'

lemma controls {f : Space2 l M → ℝ} {W : Form f}
    (c : Controls m H W) (Z : Form f) : Controls m H Z := by
  intro x
  rw [tendsto_nhds_unique (Z.second x) (W.second x)]
  exact c x

theorem units (pos : 0 < β/l.val) : OutputUnits β l (Real.sqrt (β/l.val))⁻¹ := by
  have a : 0 < (l.val:ℝ) := by positivity
  have b := (div_pos_iff_of_pos_right a).mp pos
  rw [OutputUnits,inv_pow,Real.sq_sqrt pos.le]
  field_simp

#print axioms normalized
#print axioms controls
#print axioms units

end Seed

end YMCS.Level.PureGuard
