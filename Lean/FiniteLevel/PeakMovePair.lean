import PeakMoveLinear
/-!
# A translated first-order factor and the quadratic product error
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

theorem translated_linear (hw : ‖w‖ ≤ 1) (ha : |a| ≤ h) (small : h ≤ 1)
    (d : ‖w-v‖ ≤ h*L) :
    ‖inc a w - a • Colour.lie v‖ ≤ (2+L)*h^2 := by
  have z := (abs_nonneg _).trans ha
  have e : ‖a • Colour.lie w - a • Colour.lie v‖ ≤ h*(h*L) := by
    rw [← smul_sub,← lie_sub,norm_smul,Real.norm_eq_abs,lie_isometry]
    exact mul_le_mul ha d (norm_nonneg _) z
  exact (norm_sub_le_norm_sub_add_norm_sub _ (a • Colour.lie w) _).trans
    ((add_le_add (inc_error hw ha small) e).trans_eq (by ring))

theorem inc_pair (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (ha : |a| ≤ h) (small : h ≤ 1)
    (d : ‖w-v‖ ≤ h*L) :
    ‖inc a u * inc a w - a^2 • (Colour.lie u * Colour.lie v)‖ ≤ (6+L)*h^3 := by
  have z := (abs_nonneg _).trans ha
  have eq : inc a u * inc a w - a^2 • (Colour.lie u * Colour.lie v) =
      (inc a u - a • Colour.lie u)*inc a w +
        (a • Colour.lie u)*(inc a w - a • Colour.lie v) := by
    rw [sub_mul,mul_sub,sub_add_sub_cancel,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq]
  rw [eq]
  have p := mul_le_mul (inc_error hu ha small) (inc_le hw ha small)
    (norm_nonneg _) (by positivity)
  have q₀ := mul_le_mul (tangent_le hu ha) (translated_linear hw ha small d)
    (norm_nonneg _) z
  exact (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans p)
    ((norm_mul_le _ _).trans q₀)).trans_eq (by ring))

#print axioms translated_linear
#print axioms inc_pair

end YMCS.Peak.Lattice
