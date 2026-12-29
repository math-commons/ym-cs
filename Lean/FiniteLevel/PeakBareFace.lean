import PeakBareCost
/-!
# Pointwise Wilson first variation in left sine coordinates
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

theorem Moved.face_size (p : Moved U W d) (x : Site M) (i j : Axis) :
    op.d (Torus.face W x i j) (Torus.face U x i j) ≤ 4*d := by
  let Y := Torus.face U x i j
  let A := changeSide U W x i j
  let B := changeSide U W x j i
  rw [change_face U W,← op.right B,mul_assoc,inv_mul_cancel,mul_one]
  have a : op.d (A * Y) Y ≤ 2*d := by simpa only [one_mul,op.right] using (op.right Y A 1).trans_le (p.side_le x i j)
  have b : op.d (Y*B) Y ≤ 2*d := by simpa only [mul_one,op.left] using (op.left Y B 1).trans_le (p.side_le x j i)
  have c : op.d Y (Y*B) = op.d (Y*B) Y := norm_sub_rev _ _
  exact (op.triangle _ Y _).trans ((add_le_add a (c.trans_le b)).trans_eq (by ring))

lemma bare_delta (hr : 0 < r) (sm : r ≤ 1) (hd : 0 ≤ d) (low : d ≤ 2*r^4)
    (p : op.d g 1 ≤ r^2) (a : op.d f g ≤ 4*d)
    (z : ‖sine f - sine g - u‖ ≤ 4*d*r^2+6*d^2) :
    defect f - defect g ≤ ⟪sine g,u⟫ + 442*r^4*d := by
  have b₁ := pow_le_pow_left₀ (norm_nonneg _) ((sine_lip f g).trans a) 2
  have b₂ := moved_defect hr sm hd low p a
  have b₃ : ‖sine g‖ ≤ r^2 := by
    rw [← lie_isometry,← project_sine]
    exact (project_le _).trans p
  have b₄ := (real_inner_le_norm (sine g) _).trans (mul_le_mul b₃ z (norm_nonneg _) (sq_nonneg _))
  rw [inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq] at b₄
  rw [norm_sub_sq_real,real_inner_comm] at b₁
  linarith only [bare_square f,bare_square g,b₁,b₂,b₄,
    mul_le_mul_of_nonneg_left low hd,
    mul_le_mul_of_nonneg_right (pow_le_one₀ hr.le sm (n:=2)) (sq_nonneg d)]

#print axioms Moved.face_size
#print axioms bare_delta

end YMCS.Peak.Lattice
