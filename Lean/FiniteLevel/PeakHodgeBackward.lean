import PeakHodgeDifference
/-!
# The unscaled backward difference of the vacuum kernel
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
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]
variable {z D₀ : ℝ} {u : Uniform M}
variable {A₀ : (Axis → Uniform M) → Uniform M} {T₀ : α → (Axis → Uniform M) → Uniform M} {E : ℝ}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)}
variable {k₀ : List (Tap Axis)} {paths : Axis → List (Tap Axis)}

def transportCost (b K : ℝ) := 2*b*(1+2*K) + 4*K*b

lemma deltaStar_eq (w : Uniform M) (i : Axis) :
    deltaStar i w = (direct (blank M) i).symm w-w := by
  rw [blank_back]
  rfl

theorem Matched.backward (p : Matched P paths K) (f : LinkCap U h b)
    (hh : 0 < h) (hb : 0 ≤ b) (size : ∀ i, ‖F i‖ ≤ 1) (i j : Axis) :
    ‖h • D h (direct U i).symm (liftKernel paths U F j) - deltaStar i (P F j)‖ ≤
      transportCost b K * h := by
  let W := liftKernel paths U F j
  let A := (direct U i).symm
  let B := (direct (blank M) i).symm
  have a : ‖W-P F j‖ ≤ K*(2*(b*h)) := p.close f hh hb size j
  have u : ‖A W-B W‖ ≤ 2*(b*h)*(1+2*K) :=
    (f.back_error hh hb i W).trans (mul_le_mul_of_nonneg_left
      (p.bound U size j) (by positivity))
  have v : ‖B W-B (P F j)‖ ≤ K*(2*(b*h)) := by
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact a
  have d := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add u v)
  rw [D,smul_inv_smul₀ hh.ne',deltaStar_eq,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add d a).trans_eq (by unfold transportCost; ring))

theorem Matched.curl (p : Matched P paths K) (f : LinkCap U h b)
    (hh : 0 < h) (hb : 0 ≤ b) (size : ∀ i, ‖F i‖ ≤ 1) (i j : Axis) :
    ‖h • Shift.curl h (backwards (direct U)) (liftKernel paths U F) i j -
      flatCurl (P F) i j‖ ≤ 2*transportCost b K*h := by
  rw [Shift.curl,flatCurl,smul_sub,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add (p.backward f hh hb size i j)
    (p.backward f hh hb size j i)).trans_eq (by ring))

#print axioms Matched.backward
#print axioms Matched.curl

end YMCS.Peak.Lattice
