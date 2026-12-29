import LevelCutShift
/-!
# A derivative price independent of the radius of translation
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
variable {j : E →L[ℝ] F} {u v : E} {hr : 0 < r}
def size (u v : E) := ‖u‖ + ‖v‖

omit [FiniteDimensional ℝ E] in
theorem q_bound (embed : ∀ x, ‖j x‖ ≤ ‖x‖) (u v : E) :
    ‖j u + Complex.I • j v‖ ≤ size u v := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  exact add_le_add (embed _) (embed _)

theorem slope (j : E →L[ℝ] F) (hr : 0 < r) (cap : Bounded E C)
    (tiny : size u v ≤ η*r) (x : E) : ‖(shift j u v hr).slope x‖ ≤ C*η := by
  have est (a : E) : ‖(shift j u v hr).grad x a‖ ≤ C*(‖a‖/r) := by
    change ‖fderiv ℝ (unit E) (dil r x) (dil r a)‖ ≤ _
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [scale hr]
    exact mul_le_mul_of_nonneg_right (cap.2 _) (by positivity)
  unfold Shift.slope
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real]
  refine (add_le_add (est u) (est v)).trans ?_
  rw [← mul_add,← add_div]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mpr tiny) (zero_le_one.trans cap.1)

#print axioms q_bound
#print axioms slope

end Cut

end YMCS.Level.PureGuard
