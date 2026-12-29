import PeakCurrentParts
/-!
# Telescoping the finite left rotations of a two-link path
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

def Moved (U W : Field M) (d : ℝ) := ∀ e, op.d (W e) (U e) ≤ d

def changeSide (U W : Field M) (x : Site M) (i j : Axis) :=
  side W x i j * (side U x i j)⁻¹

lemma changeSide_eq (U W : Field M) (x : Site M) (i j : Axis) :
    changeSide U W x i j = changeLink U W i x *
      (U (x,i)*changeLink U W j (Torus.step x i)*(U (x,i))⁻¹) := by
  unfold changeSide changeLink side
  group

lemma relative_size (g f : SU) : op.d (g*f⁻¹) 1 = op.d g f := by
  simpa using op.right f⁻¹ g f

lemma Moved.link (p : Moved U W d) (x : Site M) (i : Axis) :
    op.d (changeLink U W i x) 1 ≤ d := by rw [changeLink,relative_size]; exact p _

lemma Moved.side_le (p : Moved U W d) (x : Site M) (i j : Axis) :
    op.d (changeSide U W x i j) 1 ≤ 2*d := by
  rw [changeSide,relative_size,side,side,two_mul]
  exact (Forest.mul_dist _ _ _ _).trans (add_le_add (p _) (p _))

theorem Moved.piece (p : Moved U W d) (x : Site M) (i j : Axis) :
    ‖sine (changeSide U W x i j) -
      (spin U W i x + direct U i (spin U W j) x)‖ ≤ d^2 := by
  rw [changeSide_eq,direct_at,spin,spin,← sine_turn,sq]
  refine (sine_add _ _).trans (mul_le_mul (p.link x i) ?_ (norm_nonneg _)
    ((norm_nonneg _).trans (p.link x i)))
  rw [← op.right (U (x,i)),mul_assoc,inv_mul_cancel,mul_one,one_mul]
  have e := op.left (U (x,i)) (changeLink U W j (Torus.step x i)) 1
  rw [mul_one] at e
  exact e.trans_le (p.link _ _)

#print axioms changeSide_eq
#print axioms Moved.side_le
#print axioms Moved.piece

end YMCS.Peak.Lattice
