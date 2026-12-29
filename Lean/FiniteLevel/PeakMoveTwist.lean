import PeakMoveFace
/-!
# Realizing the two path identity by a link field with left increments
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

lemma scale_turn (a : ℝ) (g : SU) (u : Colour.Triple) :
    scale (Colour.adjoint g u) a = scale u a := by
  rw [scale,scale,YMCS.Ward.Link.weight,YMCS.Ward.Link.weight,curve_size,
    curve_size,LinearIsometryEquiv.norm_map]

theorem arc_conjugate (a : ℝ) (g : SU) (u : Colour.Triple) :
    arc (Colour.adjoint g u) a = g * arc u a * g⁻¹ := by
  apply Subtype.ext
  change (arc (Colour.adjoint g u) a).val = g.val * (arc u a).val * (g⁻¹).val
  have b : Colour.lie (Colour.adjoint g u) = g.val * Colour.lie u * (g⁻¹).val :=
    Colour.represent _ _
  have e : g.val * (g⁻¹).val = 1 :=
    show (g*g⁻¹).val = 1 by rw [mul_inv_cancel]; rfl
  rw [arc_value,arc_value,scale_turn,b,Matrix.mul_smul,Matrix.smul_mul,mul_add,mul_one,
    add_mul,e,Matrix.mul_smul,Matrix.smul_mul]

def twist (U : Field M) (a : ℝ) (V : Axis → Sections M) : Field M :=
  fun e => arc (V e.2 e.1) a * U e

lemma twist_off (U : Field M) (a : ℝ) (V : Axis → Sections M) (e : Site M × Axis)
    (z : V e.2 e.1 = 0) : twist U a V e = U e := by
  have p : arc 0 a = 1 := by
    apply Subtype.ext
    rw [arc_value]
    have q₀ : scale 0 a = 1 := by rw [scale,YMCS.Ward.Link.weight,curve_size]; simp
    have e₀ : Colour.lie 0 = 0 := norm_eq_zero.mp (by rw [lie_isometry,norm_zero])
    rw [q₀,e₀,smul_zero,add_zero,one_smul]
    rfl
  rw [twist,z,p,one_mul]

theorem twist_face (U : Field M) (a : ℝ) (V : Axis → Sections M)
    (x : Site M) (i j : Axis) :
    Torus.face (twist U a V) x i j =
      aroundFace (Torus.face U x i j) a (V i x) (V j x)
        (transport U i (V j) x) (transport U j (V i) x) := by
  rw [aroundFace,ray,ray,transport_at,transport_at,arc_conjugate,arc_conjugate]
  simp only [Torus.face,twist]
  group

#print axioms arc_conjugate
#print axioms twist_off
#print axioms twist_face

end YMCS.Peak.Lattice
