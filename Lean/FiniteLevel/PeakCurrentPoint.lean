import PeakCurrentSingle
/-!
# A bound for the current at one output and the residual of the real arc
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

lemma current_size (U : Field M) (z : ∀ j, ‖F j‖ ≤ b) (i : Axis) (x : Site M) :
    ‖current U 1 F i x‖ ≤ 4*b := by
  have a (j k : Axis) : ‖Shift.D 1 ((direct U j).symm) (F k)‖ ≤ 2*b := by
    rw [Shift.D,inv_one,one_smul]
    refine (norm_sub_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map,two_mul]
    exact add_le_add (z _) (z _)
  refine (norm_le_pi_norm (Shift.curl 1 (backwards (direct U)) F (i+1) (i+2)) x).trans ?_
  rw [Shift.curl]
  exact (norm_sub_le _ _).trans ((add_le_add (a _ _) (a _ _)).trans_eq (by ring))

theorem Matched.current_point (p : Matched P paths K) (cap : Cap U h) (hh : 0 < h)
    (hs : h ≤ 1) (i : Axis) (x : Site M) :
    ‖current U 1 (fieldResponse paths U) i x‖ ≤ 4*(1+2*K) := by
  apply current_size
  intro j
  rw [fieldResponse,raw_eq U hh,lift_scalar,Pi.smul_apply,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hh.le hs)).trans
    (p.bound U (cap.dual_le hh) j)

lemma test_error (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ b) (hp : 0 ≤ a) :
    -⟪v,sine (arc u a)⟫ ≤ -a*⟪v,u⟫ + b*a^3 := by
  have z := (abs_real_inner_le_norm v (sine (arc u a) - a • u)).trans
    (mul_le_mul hv (sine_arc_error hu hp) (norm_nonneg _) ((norm_nonneg _).trans hv))
  rw [inner_sub_right,real_inner_smul_right,abs_le] at z
  linarith only [z.1]

#print axioms current_size
#print axioms Matched.current_point
#print axioms test_error

end YMCS.Peak.Lattice
