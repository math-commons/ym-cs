import PeakCurrentHomogeneous
/-!
# Raw transport and vacuum rows differ to third order in the chart radius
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

def fieldResponse (paths : Axis → List (Tap Axis)) (U : Field M) :=
  liftKernel paths U (raw U)

lemma Chart.raw_bound (p : Chart U r) (i : Axis) : ‖raw U i‖ ≤ r^2 :=
  cap_dual U zero_lt_one (b:=r^2) (by simpa [Cap] using p.cap) (sq_nonneg _) i

theorem Matched.response_size (p : Matched P paths K) (z : Chart U r)
    (hr : 0 < r) (i : Axis) : ‖fieldResponse paths U i‖ ≤ r^2*(1+2*K) := by
  rw [fieldResponse,raw_eq U hr,lift_scalar,Pi.smul_apply,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (p.bound U (z.cap.dual_le hr) _) (sq_nonneg _)

theorem Matched.response_error (p : Matched P paths K) (z : Chart U r)
    (hr : 0 < r) (i : Axis) :
    ‖fieldResponse paths U i - P (raw U) i‖ ≤ 2*K*r^3 := by
  have links : LinkCap U r 1 := fun x j => by rw [one_mul]; exact z.links (x,j)
  have a := p.close links hr zero_le_one (z.cap.dual_le hr) i
  rw [fieldResponse,raw_eq U hr,lift_scalar,map_smul,Pi.smul_apply,Pi.smul_apply,← smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left a (sq_nonneg r)).trans_eq (by ring)

#print axioms Chart.raw_bound
#print axioms Matched.response_size
#print axioms Matched.response_error

end YMCS.Peak.Lattice
