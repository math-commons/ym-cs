import PeakClearChord
/-!
# Two paths with a common starting weight retain second order cancellation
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

theorem part_path (p : op.d g 1 ≤ r) (q₀ : op.d f 1 ≤ r) (hr : 0 < r) (sm : r ≤ 1)
    (ha : |a| ≤ 1) (hc : |c| ≤ 1) (e : |c-a| ≤ h) :
    ‖chord (part r a g * part r c f) - a • chord (g*f)‖ ≤ 23*r^2+h*r := by
  have z₁ := (chord_prod _ _).trans (mul_le_mul (part_size p hr sm ha)
    (part_size q₀ hr sm hc) (norm_nonneg _) (by positivity))
  have z₂ : ‖chord (part r a g)+chord (part r c f) - a • (chord g+chord f)‖ ≤
      3*r^2 + (3*r^2+h*r) := by
    rw [smul_add,add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (part_error p hr sm ha) (part_near q₀ hr sm hc e))
  have z₃ : ‖a • (chord g+chord f) - a • chord (g*f)‖ ≤ r*r := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans ((chord_prod _ _).trans
      (mul_le_mul p q₀ (norm_nonneg _) hr.le))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (chord (part r a g)+chord (part r c f)) _).trans
    ((add_le_add z₁ ((norm_sub_le_norm_sub_add_norm_sub _ (a • (chord g+chord f)) _).trans
      (add_le_add z₂ z₃))).trans_eq (by ring))

lemma face_paths (U : Field M) (x : Site M) (i j : Axis) :
    op.d (Torus.face U x i j) 1 =
    op.d (U (x,i) * U (Torus.step x i,j)) (U (x,j) * U (Torus.step x j,i)) := by
  rw [← op.right (U (x,j) * U (Torus.step x j,i)) (Torus.face U x i j) 1,one_mul]
  congr 1
  unfold Torus.face
  group

#print axioms part_path
#print axioms face_paths

end YMCS.Peak.Lattice
