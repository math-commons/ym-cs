import PeakMoveRay
/-!
# Removing the plaquette background costs a cubic error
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

lemma unit_norm (g : SU) : ‖g.val‖ = 1 := by
  have e : star g.val * g.val = 1 :=
    show (g⁻¹*g).val = 1 by rw [inv_mul_cancel]; rfl
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq,← CStarRing.norm_star_mul_self,e,norm_one,one_pow]

lemma relative_identity (A B P : SU) :
    (A*P*B⁻¹).val - P.val - (A.val-B.val) =
      ((A.val-1)*(P.val-1) - (P.val-1)*(B.val-1)) * (B⁻¹).val +
      (A.val-B.val)*((B⁻¹).val-1) := by
  have e : B.val * (B⁻¹).val = 1 :=
    show (B*B⁻¹).val = 1 by rw [mul_inv_cancel]; rfl
  change A.val*P.val*(B⁻¹).val - P.val - (A.val-B.val) = _
  calc
    _ = A.val*P.val*(B⁻¹).val - P.val*(B.val*(B⁻¹).val) - (A.val-B.val) := by rw [e,mul_one]
    _ = _ := by noncomm_ring

theorem relative_error (A B P : SU) (hh : 0 ≤ h)
    (p : op.d P 1 ≤ h^2) (e : op.d A 1 ≤ 4*h) (f : op.d B 1 ≤ 4*h)
    (d : op.d A B ≤ b*h^2) :
    ‖(A*P*B⁻¹).val - P.val - (A.val-B.val)‖ ≤ (8+4*b)*h^3 := by
  have fi : ‖(B⁻¹).val-1‖ ≤ 4*h := by
    change op.d B⁻¹ 1 ≤ _
    rw [← op.left B,mul_inv_cancel,mul_one]
    exact (norm_sub_rev _ _).trans_le f
  change ‖A.val-1‖ ≤ _ at e
  change ‖B.val-1‖ ≤ _ at f
  change ‖P.val-1‖ ≤ _ at p
  change ‖A.val-B.val‖ ≤ _ at d
  have y := (norm_sub_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul e p (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul p f (norm_nonneg _) (by positivity))))
  have z := (norm_mul_le _ _).trans
    (mul_le_mul d fi (norm_nonneg _) ((norm_nonneg _).trans d))
  rw [relative_identity]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right y (norm_nonneg _))) z).trans_eq ?_)
  rw [unit_norm]
  ring

#print axioms relative_identity
#print axioms relative_error

end YMCS.Peak.Lattice
