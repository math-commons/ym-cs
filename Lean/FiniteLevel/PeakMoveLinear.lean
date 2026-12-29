import PeakMoveProjection
/-!
# Full link increments are linear up to second order
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}

def inc (a : ℝ) (u : Colour.Triple) := (arc u a).val - 1

lemma inc_formula (a : ℝ) (u : Colour.Triple) :
    inc a u = (scale u a - 1) • (1:Block) + scale u a • (a • Colour.lie u) := by
  rw [inc,arc_value]
  module

lemma scalar_le (hu : ‖u‖ ≤ 1) (ha : |a| ≤ h) :
    ‖(scale u a - 1) • (1:Block)‖ ≤ h^2 := by
  rw [norm_smul,norm_one,mul_one,Real.norm_eq_abs]
  exact scale_close hu ha

theorem inc_le (hu : ‖u‖ ≤ 1) (ha : |a| ≤ h) (small : h ≤ 1) :
    ‖inc a u‖ ≤ 2*h := by
  have d := (abs_nonneg _).trans ha
  have e : ‖scale u a • (a • Colour.lie u)‖ ≤ h := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (scale_bounds u a).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (scale_bounds u a).2.1).trans (tangent_le hu ha)
  rw [inc_formula]
  exact (norm_add_le _ _).trans ((add_le_add (scalar_le hu ha) e).trans
    (by nlinarith only [d,small]))

theorem inc_error (hu : ‖u‖ ≤ 1) (ha : |a| ≤ h) (small : h ≤ 1) :
    ‖inc a u - a • Colour.lie u‖ ≤ 2*h^2 := by
  have e := arc_skew hu ha
  rw [arc_project] at e
  rw [inc_formula,add_sub_assoc]
  exact (norm_add_le _ _).trans ((add_le_add (scalar_le hu ha) e).trans
    (by linarith only [mul_le_mul_of_nonneg_left small (sq_nonneg h)]))

#print axioms inc_le
#print axioms inc_error

end YMCS.Peak.Lattice
