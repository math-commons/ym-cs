import LevelCutPrice
import LevelCubeValue
import Mathlib.Analysis.Analytic.Constructions
/-!
# The complex quadratic form for a three-colour mode
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Cut
open YMCS.Contour
open YMCS.Torus YMCS.Torus.Vacuum
abbrev Space := Axis → ℂ

def inject : Colour.Triple →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i => (x i : ℂ)
      map_add' := by intros; ext i; simp
      map_smul' := by intros; ext i; simp }

lemma inject_apply (x : Colour.Triple) (i : Axis) : inject x i = x i := rfl

lemma short (x : Colour.Triple) : ‖inject x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [inject_apply,Complex.norm_real]
  exact PiLp.norm_apply_le x i

def dot (y w : Space) := ∑ i, y i * w i

lemma dot_le (y w : Space) : ‖dot y w‖ ≤ 3*‖y‖*‖w‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Axis, ‖y‖*‖w‖ := sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm y i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [Axis]; ring

def quad (y : Space) := dot y y / 2

lemma real_quad (x : Colour.Triple) : quad (inject x) = ((‖x‖^2/2 : ℝ) : ℂ) := by
  simp [quad,dot,inject_apply,PiLp.norm_sq_eq_of_L2,sq_abs,← sq]

#print axioms short
#print axioms dot_le
#print axioms real_quad

end Cut

end YMCS.Level.PureGuard
