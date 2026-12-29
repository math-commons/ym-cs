import PeakCurrentSide
/-!
# The finite sine increment at a bounded face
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

lemma change_face (U W : Field M) (x : Site M) (i j : Axis) :
    Torus.face W x i j =
    changeSide U W x i j * Torus.face U x i j * (changeSide U W x j i)⁻¹ := by
  unfold changeSide side Torus.face
  group

theorem sine_relative (p : op.d g 1 ≤ 2*d) (q₀ : op.d f 1 ≤ 2*d)
    (a : op.d f₀ 1 ≤ r^2) :
    ‖sine (g*f₀*f⁻¹)-sine f₀-(sine g-sine f)‖ ≤ 4*d*r^2 + 4*d^2 := by
  have w : 0 ≤ 2*d := (norm_nonneg _).trans p
  have v : op.d f⁻¹ 1 ≤ 2*d := by
    rw [← op.left f,mul_inv_cancel,mul_one]
    exact (norm_sub_rev _ _).trans_le q₀
  have z : op.d (g*f₀) 1 ≤ 2*d+r^2 := by
    have y := op.triangle (g*f₀) f₀ 1
    rw [show op.d (g*f₀) f₀ = op.d g 1 by simpa using op.right f₀ g 1] at y
    exact y.trans (add_le_add p a)
  have e := (sine_add (g*f₀) f⁻¹).trans (mul_le_mul z v (norm_nonneg _) (by positivity))
  have b₀ := (sine_add g f₀).trans (mul_le_mul p a (norm_nonneg _) w)
  rw [sine_inv] at e
  rw [show sine (g*f₀*f⁻¹)-sine f₀-(sine g-sine f) =
    (sine (g*f₀*f⁻¹) - (sine (g*f₀) + -sine f)) + (sine (g*f₀) - (sine g+sine f₀)) by abel]
  exact (norm_add_le _ _).trans ((add_le_add e b₀).trans_eq (by ring))

#print axioms change_face
#print axioms sine_relative

end YMCS.Peak.Lattice
