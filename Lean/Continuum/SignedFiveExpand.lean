import SignedFivePlace
/-! Expand any product of measurable complex marks into bounded real masks. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}
variable {A : Fin n → Field N → ℂ}

def blend (a : Fin n → Fin 4) := ∏ j, weights (a j)
def selected (h : ∀ j, Box 7 (A j)) (a : Fin n → Fin 4) := fun j => mask (h j) (a j)

lemma blend_norm (n : ℕ) : ∑ a : Fin n → Fin 4, ‖blend a‖ = (4:ℝ)^n := by
  simp only [blend,norm_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin n) j => ‖weights j‖)]
  simp [weight_sum]

lemma mask_identity (h : Box 7 F) (U : Field N) :
    (∑ a, weights a * Unpaired.sample N (mask h a) U) = F U := by
  simpa only [Unpaired.sample,mask,unpack_input] using joined_coords (F U)

lemma mask_array (h : ∀ j, Box 7 (A j)) (x : Fin n → Site N) (U : Field N) :
    scatter x A U = ∑ a, blend a * spoke x (selected h a) U := by
  unfold scatter
  conv_lhs => arg 2; ext j; rw [← mask_identity (h j)]
  simp only [Fintype.prod_sum,prod_mul_distrib,blend,spoke,scatter,selected]

lemma expand_array (h : ∀ j, Box 7 (A j)) (x : Fin n → Site N) (β : ℝ) (k : ℤ) :
    expectation β k (scatter x A) =
      ∑ a, blend a * expectation β k (spoke x (selected h a)) := by
  have t : (fun U => density β k U * scatter x A U) = fun U =>
      ∑ a, blend a * (density β k U * spoke x (selected h a) U) := by
    funext U
    rw [mask_array h,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [expectation,t,integral_finsetSum _ (fun a _ =>
    (integ β k (spoke_meas x (selected h a)) (spoke_small x _)).const_mul (blend a)),
    Finset.sum_div]
  simp only [expectation,integral_const_mul,mul_div_assoc]

end YMCS.Marked.Shell.LocalPhase
end
