import PeakFourthMoment
/-!
# The covariant field response is exactly a sum with the Schur row weights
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
open Filter
open scoped Topology

variable {γ : Frames M} {e : Site M × Axis} {P₀ : List (Axis × Bool)}
variable {v₀ w₀ : Lattice.Uniform M}
open YMCS.Ward.Path
variable {c₀ : ℝ}
variable {C : Schur.Cov M} {β τ : ℝ}
lemma response_sum (C : Schur.Cov M) (U : Field M) (i : Axis) :
    fieldResponse (plaquettePaths C) U i =
      ∑ x, rowWeight C i x • along (direct U) (shortest x) (raw U i) := by
  simp [fieldResponse,liftKernel,plaquettePaths,taps,correction,List.map_map,Function.comp_def,
    tapAt,smul_sub,sum_sub_distrib,← sum_smul,row_one]

theorem Fourth.total (q : Fourth C K) (i : Axis) : ∑ x, |rowWeight C i x| ≤ K := by
  refine le_trans (sum_le_sum fun x _ => ?_) (q i)
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (le_add_of_nonneg_left dist_nonneg))

theorem Fourth.point (q : Fourth C K) (a₀ : Cap U r) (i : Axis) (x : Site M) :
    ‖fieldResponse (plaquettePaths C) U i x‖ ≤ K*r^2 := by
  rw [response_sum,Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (q.total i) (sq_nonneg r))
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (a₀.at_site _ _ _) (abs_nonneg _)

#print axioms response_sum
#print axioms Fourth.point

end YMCS.Peak.Lattice
