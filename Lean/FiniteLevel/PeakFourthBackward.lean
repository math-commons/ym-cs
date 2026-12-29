import PeakFourthCompare
/-!
# The extra adjoint rotation in the backward difference has the same fourth-order budget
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
lemma Reached.here (o : Site M) : Reached o o 0 := (dist_self _).le

lemma Reached.first (o : Site M) : Reached o o 1 := (dist_self _).trans_le zero_le_one

lemma Reached.previous (o : Site M) (i : Axis) : Reached o (prior o i) 1 := by
  simpa only [zero_add] using (Reached.here o).down i

theorem Fourth.backward (q : Fourth C K) (hk : 0 ≤ K) (p : RootChart U o r) (a₀ : Cap U r)
    (hr : 0 < r) (sm : r ≤ 1/300) (low : d ≤ 2*r^4) (m : Moved U W d) (i j : Axis) :
    ‖Shift.D 1 (direct U i).symm (fieldResponse (plaquettePaths C) U j) o -
      deltaStar i (plaquetteMap C (angleCurl W) j) o‖ ≤ 221000000*K*r^4 := by
  have y := p.cost (Reached.previous o i) i
  rw [allowance] at y
  have z := q.compare p a₀ hr sm low m j (Reached.previous o i)
  have e := q.compare p a₀ hr sm low m j (Reached.first o)
  have v := mul_le_mul (mul_le_mul_of_nonneg_left y (by norm_num : (0:ℝ) ≤ 2))
    (q.point a₀ j (prior o i)) (norm_nonneg _) (by positivity)
  rw [Shift.D,inv_one,one_smul,Pi.sub_apply,prior_at,deltaStar,jump,← sub_eq_add_neg,
    sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((move_back _ _ _).trans (add_le_add z v)) e).trans ?_
  linarith only [show 0 ≤ K*r^4 by positivity]

#print axioms Fourth.backward

end YMCS.Peak.Lattice
