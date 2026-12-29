import PeakFlatNegative
/-!
# Local physical square norms and translation by one positive step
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

def localNorm (h : ℝ) (o : Site M) (r : ℝ) (w : Uniform M) :=
  h*√h*fieldL2 (radius h o) r w

lemma physical_sq (hh : 0 < h) (o : Site M) (r : ℝ) (w : Uniform M) :
    (localNorm h o r w)^2 = h^3*mass (radius h o) r w := by
  rw [localNorm,mul_pow,mul_pow,Real.sq_sqrt hh.le,mass_eq]
  ring

lemma local_nonneg (hh : 0 < h) (o : Site M) (r : ℝ) (w : Uniform M) :
    0 ≤ localNorm h o r w := by unfold localNorm fieldL2; positivity

lemma local_add (hh : 0 < h) (o : Site M) (r : ℝ) (w u : Uniform M) :
    localNorm h o r (w+u) ≤ localNorm h o r w + localNorm h o r u := by
  unfold localNorm fieldL2
  rw [map_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

lemma local_neg (h : ℝ) (o : Site M) (r : ℝ) (w : Uniform M) :
    localNorm h o r (-w) = localNorm h o r w := by
  rw [localNorm,fieldL2,map_neg,norm_neg]
  rfl

lemma local_order (hh : 0 < h) (o : Site M) (e : r ≤ s) (w : Uniform M) :
    localNorm h o r w ≤ localNorm h o s w := by
  let U : Field M := fun _ => 1
  exact mul_le_mul_of_nonneg_left (((radius_radial hh o).l2_budget U).enlarge e w)
    (by positivity)

def slide (y : Site M) (w : Uniform M) : Uniform M := fun x => w (x+y)

lemma local_step (hh : 0 < h) (o : Site M) (r : ℝ) (i : Axis) (w : Uniform M) :
    localNorm h o r (slide (Prediction.d M i) w) ≤ localNorm h o (r+h) w := by
  let U : Field M := fun _ => 1
  have eq : slide (Prediction.d M i) w = direct U i w := by
    funext x
    rw [direct_at]
    exact (adj_one _).symm
  rw [eq]
  exact mul_le_mul_of_nonneg_left (((radius_radial hh o).l2_budget U).move r i w)
    (by positivity)

#print axioms physical_sq
#print axioms local_step

end YMCS.Peak.Lattice
