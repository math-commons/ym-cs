import PeakClearSplit
/-!
# The interior sine mass is paid by the actual Wilson plaquette energy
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

lemma dual_wilson (hh : 0 < h) (U : Field M) (x : Site M) (i : Axis) :
    h^4*‖dual U h i x‖^2 ≤ 2*∑ j : Axis, (1 - (Torus.face U x (j+1) (j+2)).val.trace.re / 2) := by
  let p := fun j : Axis => Torus.face U x (j+1) (j+2)
  have eq : h^4*‖dual U h i x‖^2 = ‖sine (p i)‖^2 := by
    rw [dual,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    unfold p
    field_simp
  rw [eq,← lie_isometry,← project_sine]
  refine (pow_le_pow_left₀ (norm_nonneg _) (project_le _) 2).trans ?_
  rw [wilson_norm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact single_le_sum (f:=fun j => 1-(p j).val.trace.re/2)
    (fun j _ => by linarith only [trace_le (p j)]) (mem_univ i)

theorem Separated.wilson {Y : Field M} (p : Separated o h R F (dual Y h) E)
    (hh : 0 < h) (hs : s ≤ R) (i : Axis) :
    h*(h^3*mass (radius h o) s (F i)) ≤ 2*energy Y := by
  have eq : mass (radius h o) s (F i) = mass (radius h o) s (dual Y h i) := by
    refine sum_congr rfl fun x hx => ?_
    rw [p.core i x ((mem_filter.mp hx).2.trans hs)]
  rw [eq,← mul_assoc,show h*h^3 = h^4 by ring,mass,energy,mul_sum,mul_sum]
  refine (sum_le_sum fun x _ => dual_wilson hh Y x i).trans ?_
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_
  intro x _ _
  exact le_trans (by positivity) (dual_wilson hh Y x i)

#print axioms dual_wilson
#print axioms Separated.wilson

end YMCS.Peak.Lattice
