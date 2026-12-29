import ContourMotion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
/-!
# A fixed smooth cutoff on the unit ball with bounded derivative
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Cut
open YMCS.Contour
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {C η r : ℝ}
def unit (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiffBump (0:E) := ⟨1/2,1,by norm_num,by norm_num⟩

def Bounded (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : ℝ) :=
  1 ≤ C ∧ ∀ x, ‖fderiv ℝ (unit E) x‖ ≤ C

theorem bound (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ C : ℝ, Bounded E C := by
  have c : Continuous (fderiv ℝ (unit E)) :=
    (show ContDiff ℝ 1 (unit E) from (unit E).contDiff).continuous_fderiv one_ne_zero
  have s : HasCompactSupport (fderiv ℝ (unit E)) := (unit E).hasCompactSupport.fderiv ℝ
  obtain ⟨b,h⟩ := (s.isCompact_range c).exists_bound_of_continuousOn
    (continuousOn_id)
  exact ⟨max 1 b,le_max_left _ _,fun x => (h _ ⟨x,rfl⟩).trans (le_max_right _ _)⟩

#print axioms bound

end Cut

end YMCS.Level.PureGuard
