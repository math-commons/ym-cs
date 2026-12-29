import PeakClearCopies
/-!
# The discrepancy of the combined curvature is confined to the shell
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

theorem Separated.equal_off (p : Separated o h R F D E) (i : Axis) (x : Site M)
    (a : x ∉ shell o h R) : (D+E-F) i x = 0 := by
  rw [Pi.sub_apply,Pi.add_apply,Pi.sub_apply,Pi.add_apply]
  by_cases small : radius h o x ≤ R
  · rw [p.core _ _ small,p.inside _ _ (by linarith),add_zero,sub_self]
  have high : R+8 < radius h o x :=
    lt_of_not_ge (fun e => a ((shell_mem ..).mpr ⟨lt_of_not_ge small,e⟩))
  rw [p.outside _ _ (by linarith),p.exterior _ _ high,zero_add,sub_self]

theorem Separated.difference (p : Separated o h R F D E) (hh : 0 < h)
    (f : ∀ j, ‖F j‖ ≤ c) (d₀ : ∀ j, ‖D j‖ ≤ c) (e : ∀ j, ‖E j‖ ≤ c) (i : Axis) :
    oneMass h ((D+E-F) i) ≤ h^3*(shell o h R).card*(3*c) := by
  have eq := sum_subset (f:=fun x => ‖(D+E-F) i x‖) (subset_univ (shell o h R))
    (fun x _ hx => by rw [p.equal_off i x hx,norm_zero])
  have z : ‖(D+E-F) i‖ ≤ 3*c := by
    rw [Pi.sub_apply,Pi.add_apply]
    exact (norm_sub_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add (d₀ i) (e i))) (f i)).trans_eq (by ring))
  rw [oneMass,← eq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (sum_le_sum fun x _ => (norm_le_pi_norm _ x).trans z).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

#print axioms Separated.equal_off
#print axioms Separated.difference

end YMCS.Peak.Lattice
