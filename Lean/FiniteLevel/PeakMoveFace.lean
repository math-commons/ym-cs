import PeakMoveCross
/-!
# A quantitative skew expansion and a new face cap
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

def aroundFace (g : SU) (a : ℝ) (u v w z : Colour.Triple) :=
  ray a u w * g * (ray a v z)⁻¹

theorem FaceData.error (p : FaceData h a L u v w z) (e : op.d g 1 ≤ h^2) :
    ‖(aroundFace g a u v w z).val - g.val -
      ((ray a u w).val-(ray a v z).val)‖ ≤ (72+8*L)*h^3 := by
  exact (relative_error _ _ _ p.pos e (ray_near p.one p.across p.size p.small)
    (ray_near p.two p.back p.size p.small) p.cancel).trans_eq (by ring)

theorem FaceData.sine (p : FaceData h a L u v w z) (e : op.d g 1 ≤ h^2) :
    ‖Lattice.sine (aroundFace g a u v w z) - Lattice.sine g - faceJet a u v w z‖ ≤
      (88+10*L)*h^3 := by
  have f := (project_le _).trans (p.error e)
  rw [map_sub] at f
  have y := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add f p.skew)
  rw [← lie_isometry,lie_sub,lie_sub,← project_sine,← project_sine,← map_sub,
    sub_sub_sub_cancel_right]
  exact y.trans_eq (by ring)

theorem FaceData.bound (p : FaceData h a L u v w z) (e : op.d g 1 ≤ h^2) (hl : 0 ≤ L) :
    op.d (aroundFace g a u v w z) 1 ≤ (89+10*L)*h^2 := by
  have b : ‖(ray a u w).val-(ray a v z).val‖ ≤ (16+2*L)*h^2 := p.cancel
  have f := (norm_le_norm_sub_add _ _).trans (add_le_add (p.error e) b)
  refine (op.triangle _ g _).trans ((add_le_add f e).trans ?_)
  have s₀ := mul_le_mul_of_nonneg_left p.small (sq_nonneg h)
  linarith only [mul_le_mul_of_nonneg_left s₀ (show 0 ≤ 72+8*L by positivity)]

#print axioms FaceData.sine
#print axioms FaceData.bound

end YMCS.Peak.Lattice
