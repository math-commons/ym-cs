import PeakWorkCompact
/-!
# Uniform bounds on the true and approximating fields after perturbation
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
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}

lemma cap_dual (U : Field M) (hh : 0 < h)
    (e : ∀ x i j, op.d (Torus.face U x i j) 1 ≤ b*h^2) (hb : 0 ≤ b) (i : Axis) :
    ‖dual U h i‖ ≤ b := by
  refine (pi_norm_le_iff_of_nonneg hb).mpr fun x => ?_
  rw [dual,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    ← lie_isometry,← project_sine]
  exact (mul_le_mul_of_nonneg_left ((project_le _).trans (e x _ _)) (sq_nonneg _)).trans_eq
    (by field_simp)

def modelField (U : Field M) (h a : ℝ) (V : Axis → Sections M) :=
  approxField (dual U h) (linearFace U h V) (squareFace V) a

theorem remnant_eq (U : Field M) (h a : ℝ) (V : Axis → Sections M) :
    dual (twist U (a*h) V) h - modelField U h a V = remnant U h a V := by
  funext i
  rw [modelField,approxField,Pi.sub_apply,Pi.add_apply,← sub_sub]
  rfl

theorem SmoothProbe.uniform (p : SmoothProbe U h L V) (cap : Cap U h) (hh : 0 < h)
    (sm : h ≤ 1) (ha : |a| ≤ 1) (hl : 0 ≤ L) (i : Axis) :
    ‖dual (twist U (a*h) V) h i‖ ≤ 177+20*L ∧
    ‖modelField U h a V i‖ ≤ 177+20*L := by
  have e := cap_dual _ hh (p.new_cap cap hh sm ha hl) (by positivity) i
  have d : ‖remnant U h a V i‖ ≤ (88+10*L)*h :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (p.expansion cap hh sm ha i)
  rw [← remnant_eq,Pi.sub_apply,norm_sub_rev] at d
  have y := norm_le_norm_sub_add (modelField U h a V i) (dual (twist U (a*h) V) h i)
  constructor
  · linarith only [e,hl]
  linarith only [y,e,d,mul_le_mul_of_nonneg_left sm (show 0 ≤ 88+10*L by positivity)]

#print axioms cap_dual
#print axioms SmoothProbe.uniform

end YMCS.Peak.Lattice
