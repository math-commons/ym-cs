import ParityLiftRows
import Descent4G
import AxialUniform
import SelectedInputs
/-!
# The checked kernel estimates give a common constant for all lift maps
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open Cells Schur.Estimate LatticePaths Prediction
open YMCS.Ward.Path YMCS.HighForm.Series
variable {M : Shape} {l : ℕ+} {r c β τ : ℝ} {A : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {P : Potential l M} {S : EdgeRows l M}
    (hr : 0 ≤ r) (q : Representative B P S r c)

theorem uniform_lift (ht : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → BoundedLift l τ K := by
  obtain ⟨μ,D,u,w,a⟩ := YMCS.Descent.four_G ht
  obtain ⟨γ,Z,p,z,g⟩ := Axial.uniform_links ht w.le
  refine ⟨7*Z,by positivity,?_⟩
  intro l o h
  have e := lt_min p u
  have f : FaceTest l τ (min γ μ) D := Criterion.face_cut (min_le_right _ _) (a l o h)
  intro n M β C A st
  exact bounded_of_smooth e.le z (g (by omega) e (min_le_left _ _) f) st

#print axioms uniform_lift
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
end
