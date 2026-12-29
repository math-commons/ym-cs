import PeakClearPart
/-!
# A two-link fractional path is close to its interpolated chord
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

def chord (g : SU) : Block := g.val - 1

lemma chord_size (g : SU) : ‖chord g‖ = op.d g 1 := rfl
lemma chord_diff (g f : SU) : ‖chord g - chord f‖ = op.d g f := by
  rw [chord,chord,sub_sub_sub_cancel_right]
  rfl

lemma chord_prod (g f : SU) :
    ‖chord (g*f) - (chord g + chord f)‖ ≤ op.d g 1 * op.d f 1 := by
  rw [show chord (g*f) - (chord g + chord f) = chord g * chord f from
    show g.val*f.val-1-((g.val-1)+(f.val-1)) = (g.val-1)*(f.val-1) by noncomm_ring]
  exact norm_mul_le _ _

theorem part_size (p : op.d g 1 ≤ r) (hr : 0 < r) (sm : r ≤ 1) (ha : |a| ≤ 1) :
    op.d (part r a g) 1 ≤ 4*r := by
  have d : ‖a • chord g‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,chord_size]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans p
  rw [← chord_size]
  refine (norm_le_norm_sub_add _ (a • chord g)).trans ((add_le_add (part_error p hr sm ha) d).trans ?_)
  nlinarith only [hr,sm]

lemma part_near (p : op.d g 1 ≤ r) (hr : 0 < r) (sm : r ≤ 1)
    (hc : |c| ≤ 1) (e : |c-a| ≤ h) :
    ‖chord (part r c g) - a • chord g‖ ≤ 3*r^2+h*r := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c • chord g) _).trans
    (add_le_add (part_error p hr sm hc) ?_)
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,chord_size]
  exact mul_le_mul e p (norm_nonneg _) ((abs_nonneg _).trans e)

#print axioms chord_prod
#print axioms part_size
#print axioms part_near

end YMCS.Peak.Lattice
