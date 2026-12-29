import PeakLatticeField
/-!
# The commutator bound for an actual bounded-plaquette background
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
def Cap (U : Field M) (h : ℝ) :=
  ∀ x i j, op.d (Torus.face U x i j) 1 ≤ h^2

theorem face_at (U : Field M) (i j : Axis) (h : ℝ) (v : Sections M) (x : Site M) :
    Shift.face h (transport U i) (transport U j) v x =
    (h⁻¹)^2 • (Colour.adjoint (Torus.face U x i j) (v x) - v x) := by
  rw [Shift.face_eq]
  change (h⁻¹)^2 • (transport U i (transport U j _) x - v x) = _
  rw [square,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

theorem Cap.norm (f : Cap U h) (hh : 0 < h) (i j : Axis) (v : Sections M) :
    ‖Shift.face h (transport U i) (transport U j) v‖ ≤ 2*‖v‖ := by
  refine sections_le (by norm_num) ?_
  intro x
  rw [face_at,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (turn_small _ _) (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (f x i j) (by norm_num : (0:ℝ) ≤ 2))
    (norm_nonneg _)) (sq_nonneg _)).trans_eq ?_
  field_simp

theorem Cap.curve (f : Cap U h) (hh : 0 < h) (i j : Axis) :
    Curved h (transport U i) (transport U j) 2 := by
  intro v
  have a₀ := f.norm hh i j (transport U j (transport U i v))
  simpa only [Shift.face,LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.norm_map] using a₀

#print axioms face_at
#print axioms Cap.norm
#print axioms Cap.curve

end YMCS.Peak.Lattice
