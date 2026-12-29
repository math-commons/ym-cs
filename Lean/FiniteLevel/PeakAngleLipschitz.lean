import PeakAngleChart
/-!
# A uniform Lipschitz bound for the chart with the Wilson defect as scalar correction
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
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

variable {γ : Frames M} {e : Site M × Axis} {P₀ : List (Axis × Bool)}
variable {v₀ w₀ : Lattice.Uniform M}
open YMCS.Ward.Path
variable {c₀ : ℝ}
lemma defect_diff (p : op.d g 1 ≤ a) (q : op.d f 1 ≤ a) (m : op.d f g ≤ d) :
    |defect f - defect g| ≤ d*a := by
  have x : 0 ≤ op.d f 1 := norm_nonneg _
  have y : 0 ≤ op.d g 1 := norm_nonneg _
  have u₀ := op.triangle f g 1
  have u₁ := op.triangle g f 1
  rw [show op.d g f = op.d f g from norm_sub_rev _ _] at u₁
  have z := add_nonneg x y
  have b : op.d f 1 + op.d g 1 ≤ 2*a := by linarith
  have hd : 0 ≤ d := (norm_nonneg _).trans m
  apply abs_sub_le_iff.mpr
  constructor
  · linarith only [defect_distance f,defect_distance g,
      mul_le_mul (show op.d f 1 - op.d g 1 ≤ d by linarith) b z hd]
  linarith only [defect_distance f,defect_distance g,
    mul_le_mul (show op.d g 1 - op.d f 1 ≤ d by linarith) b z hd]

lemma angle_real (p : op.d g 1 ≤ 1) : (1-defect g) • angleVec g = sine g := by
  have a := cos_lower p
  rw [angleVec,smul_inv_smul₀ (by linarith : 1-defect g ≠ 0)]

lemma angle_increment (p : op.d g 1 ≤ 1) (q : op.d f 1 ≤ 1) :
    (1-defect g) • (angleVec f - angleVec g) =
      (sine f - sine g) + (defect f - defect g) • angleVec f := by
  rw [← angle_real q,← angle_real p]
  module

theorem angle_lip (p : op.d g 1 ≤ 1) (q : op.d f 1 ≤ 1) (m : op.d f g ≤ d) :
    ‖angleVec f - angleVec g‖ ≤ 6*d := by
  have z := norm_add_le (sine f - sine g) ((defect f-defect g) • angleVec f)
  have y := cos_lower p
  rw [← angle_increment p q,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < 1-defect g)] at z
  have hd : 0 ≤ d := (norm_nonneg _).trans m
  linarith only [z,(sine_lip _ _).trans m,
    mul_le_mul (defect_diff p q m) ((angle_size q).trans
      (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 2))) (norm_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right y (norm_nonneg (angleVec f-angleVec g))]

#print axioms defect_diff
#print axioms angle_lip

end YMCS.Peak.Lattice
