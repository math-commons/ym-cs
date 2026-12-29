import PeakAngleLipschitz
/-!
# The left relative sine agrees with angular subtraction to first order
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
theorem angle_error (p : op.d g 1 ≤ a) (q : op.d f 1 ≤ a) (ha : a ≤ 1) (m : op.d f g ≤ d) :
    ‖angleVec f-angleVec g-(sine f-sine g)‖ ≤ 5*d*a^2 := by
  have h₁ := p.trans ha
  have h₂ := q.trans ha
  have z : angleVec f-angleVec g-(sine f-sine g) =
      defect g • (angleVec f-angleVec g) + (defect f-defect g) • angleVec f := by
    rw [← angle_real h₂,← angle_real h₁]
    module
  have hd : 0 ≤ d := (norm_nonneg _).trans m
  have hp : 0 ≤ a := (norm_nonneg _).trans p
  have nn : 0 ≤ defect g := by linarith only [defect_distance g,sq_nonneg (op.d g 1)]
  rw [z]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg nn]
  refine (add_le_add (mul_le_mul (defect_le p) (angle_lip h₁ h₂ m) (norm_nonneg _) (by positivity))
    (mul_le_mul (defect_diff p q m) ((angle_size h₂).trans
    (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 2))) (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem angle_relative (p : op.d g 1 ≤ a) (q : op.d f 1 ≤ a) (ha : a ≤ 1) (m : op.d f g ≤ d) :
    ‖angleVec f-angleVec g-sine (f*g⁻¹)‖ ≤ 6*d*a := by
  have hd : 0 ≤ d := (norm_nonneg _).trans m
  have hp : 0 ≤ a := (norm_nonneg _).trans p
  have u₀ := sine_add (f*g⁻¹) g
  rw [mul_assoc,inv_mul_cancel,mul_one,relative_size,
    show sine f-(sine (f*g⁻¹)+sine g) = sine f-sine g-sine (f*g⁻¹) by abel] at u₀
  refine (norm_sub_le_norm_sub_add_norm_sub _ (sine f-sine g) _).trans ?_
  linarith only [angle_error p q ha m,u₀.trans (mul_le_mul m p (norm_nonneg _) hd),
    mul_le_mul_of_nonneg_left (pow_le_of_le_one hp ha (show 2 ≠ 0 by decide)) hd]

#print axioms angle_error
#print axioms angle_relative

end YMCS.Peak.Lattice
