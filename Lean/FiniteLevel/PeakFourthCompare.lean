import PeakFourthFormula
/-!
# Pointwise comparison of the entire transported field and its linearization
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
theorem Fourth.compare (q : Fourth C K) (p : RootChart U o r) (a₀ : Cap U r)
    (hr : 0 < r) (sm : r ≤ 1/300) (low : d ≤ 2*r^4) (m : Moved U W d)
    (i : Axis) (hx : Reached o x 1) :
    ‖fieldResponse (plaquettePaths C) U i x - plaquetteMap C (angleCurl W) i x‖ ≤
      110000000*K*r^4 := by
  rw [response_sum]
  change ‖_ - convolve (rowWeight C i) (angleCurl W i) x‖ ≤ _
  rw [convolve,Finset.sum_apply,Finset.sum_apply,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_comm 110000000 K,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (q i) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (p.shortest_error a₀ hr sm low m i y hx) (abs_nonneg _)).trans_eq
    (by ring)

#print axioms Fourth.compare

end YMCS.Peak.Lattice
