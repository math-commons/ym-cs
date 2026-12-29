import PeakMoveTwist
/-!
# A compactly supported scaled probe and its first two face coefficients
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

structure SmoothProbe (U : Field M) (h L : ℝ) (V : Axis → Sections M) : Prop where
  size : ∀ i x, ‖V i x‖ ≤ 1
  drift : ∀ i j x, ‖transport U i (V j) x - V j x‖ ≤ h*L

def linearFace (U : Field M) (h : ℝ) (V : Axis → Sections M) (i : Axis) :
    Uniform M := fun x => Shift.curl h (transport U) V (i+1) (i+2) x
def squareFace (V : Axis → Sections M) (i : Axis) :
    Uniform M := fun x => lieBracket (V (i+1) x) (V (i+2) x)

theorem SmoothProbe.data (p : SmoothProbe U h L V) (hh : 0 < h) (sm : h ≤ 1)
    (ha : |a| ≤ 1) (x : Site M) (i j : Axis) :
    FaceData h (a*h) L (V i x) (V j x)
      (transport U i (V j) x) (transport U j (V i) x) := by
  have b (i j : Axis) : ‖transport U i (V j) x‖ ≤ 1 := by
    rw [transport_at,LinearIsometryEquiv.norm_map]
    exact p.size _ _
  refine ⟨hh.le,sm,?_,p.size i x,p.size j x,b _ _,b _ _,p.drift _ _ _,p.drift _ _ _⟩
  rw [abs_mul,abs_of_pos hh]
  exact mul_le_of_le_one_left hh.le ha

theorem scaled_face (hh : 0 < h) (a : ℝ) (U : Field M) (V : Axis → Sections M)
    (x : Site M) (i j : Axis) :
    (h⁻¹)^2 • faceJet (a*h) (V i x) (V j x)
      (transport U i (V j) x) (transport U j (V i) x) =
      a • Shift.curl h (transport U) V i j x + a^2 • lieBracket (V i x) (V j x) := by
  have c₁ : (h⁻¹)^2 * (a*h) = a*h⁻¹ := by field_simp
  have c₂ : (h⁻¹)^2 * (a*h)^2 = a^2 := by field_simp
  change _ = a • (h⁻¹ • (transport U i (V j) x - V j x) -
    h⁻¹ • (transport U j (V i) x - V i x)) + _
  rw [faceJet,smul_add,smul_smul,smul_smul,c₁,c₂,← smul_sub,smul_smul]

#print axioms SmoothProbe.data
#print axioms scaled_face

end YMCS.Peak.Lattice
