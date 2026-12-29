import PeakChordBridge
/-!
# The difference of opposite paths changes at second order in the mesh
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

theorem Chart.bridge_gap (p : Chart U r) (q₀ : Chart W r)
    (sm : r ≤ 1/4) (u₀ : Interval s t) (x : Site M) (i j : Axis) :
    ‖gap (bridge U W t) x i j - gap (bridge U W s) x i j‖ ≤ 378*(t-s)*r^2 := by
  have a : ‖(t-s) • (gap W x i j-gap U x i j)‖ ≤ (t-s)*(r^2+r^2) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg u₀.diff]
    apply mul_le_mul_of_nonneg_left _ u₀.diff
    refine (norm_sub_le _ _).trans ?_
    rw [gap_face,gap_face]
    exact add_le_add (q₀.cap x i j) (p.cap x i j)
  let err (i j : Axis) := (side (bridge U W t) x i j).val - (side (bridge U W s) x i j).val -
      (t-s) • ((side W x i j).val-(side U x i j).val)
  have z : gap (bridge U W t) x i j - gap (bridge U W s) x i j =
      err i j - err j i + (t-s) • (gap W x i j-gap U x i j) := by
    unfold err gap
    module
  rw [z]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
    (p.bridge_side q₀ sm u₀ x i j) (p.bridge_side q₀ sm u₀ x j i))) a).trans_eq (by ring))

theorem Chart.bridge_face (p : Chart U r) (q₀ : Chart W r)
    (sm : r ≤ 1/4) (u₀ : Interval 0 t) (x : Site M) (i j : Axis) :
    op.d (Torus.face (bridge U W t) x i j) 1 ≤ 379*r^2 := by
  have e := p.bridge_gap q₀ sm u₀ x i j
  rw [bridge_zero,sub_zero] at e
  rw [← gap_face]
  refine (norm_le_norm_sub_add _ (gap U x i j)).trans ?_
  rw [gap_face U]
  linarith only [e,p.cap x i j,mul_le_of_le_one_left (sq_nonneg r) u₀.right]

#print axioms Chart.bridge_gap
#print axioms Chart.bridge_face

end YMCS.Peak.Lattice
