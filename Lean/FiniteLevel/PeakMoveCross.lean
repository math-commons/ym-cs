import PeakMoveRelative
/-!
# Two ordered link paths leave the Lie bracket with a positive sign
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

def faceJet (a : ℝ) (u v w z : Colour.Triple) :=
  a • (w-v-(z-u)) + a^2 • lieBracket u v

theorem ray_sign (a : ℝ) (u v w z : Colour.Triple) :
    rayJet a u w v - rayJet a v z u = Colour.lie (faceJet a u v w z) := by
  have p : project (a^2 • (Colour.lie u * Colour.lie v)) -
      project (a^2 • (Colour.lie v * Colour.lie u)) = a^2 • Colour.lie (lieBracket u v) := by
    rw [← map_sub,← smul_sub,← bracket_lie,map_smul,project_lie]
  rw [rayJet,rayJet,add_sub_add_comm,p,faceJet,Colour.plus,Colour.times,Colour.times,
    lie_sub,lie_sub,lie_sub]
  module

structure FaceData (h a L : ℝ) (u v w z : Colour.Triple) : Prop where
  pos : 0 ≤ h
  small : h ≤ 1
  size : |a| ≤ h
  one : ‖u‖ ≤ 1
  two : ‖v‖ ≤ 1
  across : ‖w‖ ≤ 1
  back : ‖z‖ ≤ 1
  drift : ‖w-v‖ ≤ h*L
  other : ‖z-u‖ ≤ h*L

theorem FaceData.cancel (p : FaceData h a L u v w z) :
    op.d (ray a u w) (ray a v z) ≤ (16+2*L)*h^2 := by
  have e := ray_linear p.one p.across p.size p.small p.drift
  have f := ray_linear p.two p.back p.size p.small p.other
  rw [add_comm (Colour.lie v)] at f
  have b := (norm_sub_le _ _).trans (add_le_add e f)
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at b
  exact b.trans_eq (by ring)

theorem FaceData.skew (p : FaceData h a L u v w z) :
    ‖project ((ray a u w).val - (ray a v z).val) - Colour.lie (faceJet a u v w z)‖ ≤
      (16+2*L)*h^3 := by
  have e := ray_skew p.one p.across p.size p.small p.drift
  have f := ray_skew p.two p.back p.size p.small p.other
  have b := (norm_sub_le _ _).trans (add_le_add e f)
  rw [sub_sub_sub_comm,← map_sub,sub_sub_sub_cancel_right,ray_sign] at b
  exact b.trans_eq (by ring)

#print axioms ray_sign
#print axioms FaceData.cancel
#print axioms FaceData.skew

end YMCS.Peak.Lattice
