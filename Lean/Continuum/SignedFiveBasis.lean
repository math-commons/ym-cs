import SignedFivePitchRate
/-! A four-mask expansion with arbitrary width and arbitrary complex coefficients per point. -/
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
variable {b : ℕ}
def chosenPart (h : ∀ j, Box r (A j)) (a : Fin n → Fin 4) := fun j => mask (h j) (a j)

lemma part_identity (h : Box r F) (U : Field N) :
    (∑ a, weights a * Unpaired.sample N (mask h a) U) = F U := by
  simpa only [Unpaired.sample,mask,unpack_input] using joined_coords (F U)

lemma all_parts (h : ∀ j, Box r (A j)) (x : Fin n → Site N) (U : Field N) :
    scatter x A U = ∑ a, blend a * spoke x (chosenPart h a) U := by
  unfold scatter
  conv_lhs => arg 2; ext j; rw [← part_identity (h j)]
  simp only [Fintype.prod_sum,prod_mul_distrib,blend,spoke,scatter,chosenPart]

lemma factor_parts (h : ∀ j, Box r (A j)) (x : Fin n → Site N) (β : ℝ) (k : ℤ) :
    expectation β k (scatter x A) =
      ∑ a, blend a * expectation β k (spoke x (chosenPart h a)) := by
  have t : (fun U => density β k U * scatter x A U) = fun U =>
      ∑ a, blend a * (density β k U * spoke x (chosenPart h a) U) := by
    funext U
    rw [all_parts h,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [expectation,t,integral_finsetSum _ (fun a _ =>
    (integ β k (spoke_meas x (chosenPart h a)) (spoke_small x _)).const_mul (blend a)),
    Finset.sum_div]
  simp only [expectation,integral_const_mul,mul_div_assoc]


end YMCS.Marked.Shell.LocalPhase
end
