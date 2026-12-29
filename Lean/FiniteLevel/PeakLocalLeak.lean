import PeakLocalCut
/-!
# A single positive cost for the forward and backward boundary terms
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

def leak (χ : Site M → ℝ) (h : ℝ) (F : Axis → Uniform M) (x : Site M) :=
  ∑ i, ∑ j, ((plus χ h x i)^2 * ‖F j (Torus.step x i)‖^2 +
    (minus χ h x i)^2 * ‖F j (prior x i)‖^2)

lemma leak_pos (χ : Site M → ℝ) (h : ℝ) (F : Axis → Uniform M) (x : Site M) :
    0 ≤ leak χ h F x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

lemma leak_entry (χ : Site M → ℝ) (h : ℝ) (F : Axis → Uniform M) (x : Site M)
    (i j : Axis) :
    (plus χ h x i)^2 * ‖F j (Torus.step x i)‖^2 +
    (minus χ h x i)^2 * ‖F j (prior x i)‖^2 ≤ leak χ h F x := by
  let e (i j : Axis) := (plus χ h x i)^2 * ‖F j (Torus.step x i)‖^2 +
    (minus χ h x i)^2 * ‖F j (prior x i)‖^2
  have z₀ (i j : Axis) : 0 ≤ e i j := by unfold e; positivity
  exact (single_le_sum (f:=e i) (fun t _ => z₀ i t) (mem_univ j)).trans
    (single_le_sum (f:=fun a => ∑ b, e a b)
      (fun a _ => sum_nonneg fun b _ => z₀ a b) (mem_univ i))

lemma forward_error (U : Field M) (χ : Site M → ℝ) (h : ℝ) (F : Axis → Uniform M)
    (x : Site M) (i j : Axis) :
    ‖plus χ h x i • direct U i (F j) x‖ ≤ √(leak χ h F x) := by
  apply Real.le_sqrt_of_sq_le
  rw [norm_smul,direct_at,LinearIsometryEquiv.norm_map,mul_pow,Real.norm_eq_abs,sq_abs]
  exact (le_add_of_nonneg_right (by positivity)).trans (leak_entry χ h F x i j)

lemma backward_error (U : Field M) (χ : Site M → ℝ) (h : ℝ) (F : Axis → Uniform M)
    (x : Site M) (i j : Axis) :
    ‖minus χ h x i • (direct U i).symm (F j) x‖ ≤ √(leak χ h F x) := by
  apply Real.le_sqrt_of_sq_le
  change ‖minus χ h x i •
    (Colour.adjoint (U (prior x i,i))).symm (F j (prior x i))‖^2 ≤ _
  rw [norm_smul,LinearIsometryEquiv.norm_map,mul_pow,Real.norm_eq_abs,sq_abs]
  exact (le_add_of_nonneg_left (by positivity)).trans (leak_entry χ h F x i j)

#print axioms forward_error
#print axioms backward_error

end YMCS.Peak.Lattice
