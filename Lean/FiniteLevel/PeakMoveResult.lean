import PeakMoveScaled
/-!
# Nonlinear plaquette expansion and endpoint cap for the original links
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

def predicted (U : Field M) (h a : ℝ) (V : Axis → Sections M) (i : Axis) :=
  a • linearFace U h V i + a^2 • squareFace V i

def remnant (U : Field M) (h a : ℝ) (V : Axis → Sections M) (i : Axis) :=
  dual (twist U (a*h) V) h i - dual U h i - predicted U h a V i

theorem SmoothProbe.expansion (p : SmoothProbe U h L V) (cap : Cap U h)
    (hh : 0 < h) (sm : h ≤ 1) (ha : |a| ≤ 1) (i : Axis) (x : Site M) :
    ‖remnant U h a V i x‖ ≤ (88+10*L)*h := by
  have e := (p.data hh sm ha x (i+1) (i+2)).sine (cap x (i+1) (i+2))
  rw [← twist_face] at e
  have q₀ := mul_le_mul_of_nonneg_left e (sq_nonneg h⁻¹)
  rw [← Real.norm_of_nonneg (sq_nonneg h⁻¹),← norm_smul,smul_sub,smul_sub,
    scaled_face hh,Real.norm_of_nonneg (sq_nonneg h⁻¹)] at q₀
  exact q₀.trans_eq (by field_simp)

theorem SmoothProbe.new_cap (p : SmoothProbe U h L V) (cap : Cap U h)
    (hh : 0 < h) (sm : h ≤ 1) (ha : |a| ≤ 1) (hl : 0 ≤ L)
    (x : Site M) (i j : Axis) :
    op.d (Torus.face (twist U (a*h) V) x i j) 1 ≤ (89+10*L)*h^2 := by
  rw [twist_face]
  exact (p.data hh sm ha x i j).bound (cap x i j) hl

theorem SmoothProbe.new_links (p : SmoothProbe U h L V) (link : LinkCap U h b)
    (hh : 0 < h) (sm : h ≤ 1) (ha : |a| ≤ 1) :
    LinkCap (twist U (a*h) V) h (b+2) := by
  intro x i
  have e : |a*h| ≤ h := by
    rw [abs_mul,abs_of_pos hh]
    exact mul_le_of_le_one_left hh.le ha
  rw [twist]
  refine (op.triangle _ (U (x,i)) _).trans ?_
  have q₀ := op.right (U (x,i)) (arc (V i x) (a*h)) 1
  rw [one_mul] at q₀
  rw [q₀]
  exact (add_le_add (inc_le (p.size i x) e sm) (link x i)).trans_eq (by ring)

#print axioms SmoothProbe.expansion
#print axioms SmoothProbe.new_cap
#print axioms SmoothProbe.new_links

end YMCS.Peak.Lattice
