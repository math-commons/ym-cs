import CloverShellTangentChange
/-! Control signed normalization by deleting a single active site that meets the test support. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

open ProbabilityTheory
variable {W₁ : (ι → E) → ℂ}

variable {J : Finset ι → (ι → E) → ℂ}

structure Model (μ : Measure (ι → E)) (J : Finset ι → (ι → E) → ℂ) (K : ℝ) : Prop where
  independent : iIndepFun (fun i (X : ι → E) => X i) μ
  empty : J ∅ = 1
  localAt : ∀ A, ∃ M, Local A M (J A)
  step : ∀ A, ∀ i ∈ A, ∃ H, Price μ (A.erase i) H K ∧
    ∀ x, J A x = J (A.erase i) x * (H x + 1)

lemma reads_insert (w : Integrable W μ) (a : Reads μ (A.erase i) W ‖Z μ W‖)
    (c : Price μ (A.erase i) H K) (k : K ≤ 1/4) (e : ∀ x, W₁ x = W x * (H x + 1))
    (u : Local S p f) (y : i ∈ S ∩ A) :
    ‖∫ x, W₁ x * f x ∂μ‖ ≤ ‖Z μ W₁‖ * 2^(S ∩ A).card * p := by
  have b := insertion w a c e u
  have z := lower_change w a c e
  have g : ‖Z μ W‖*K + ‖Z μ W‖ ≤ ‖Z μ W₁‖*2 := by
    nlinarith only [z,mul_le_mul_of_nonneg_left k (norm_nonneg (Z μ W)),norm_nonneg (Z μ W)]
  have r : (S ∩ A).card = (S ∩ A.erase i).card + 1 := by
    rw [show S ∩ A.erase i = (S ∩ A).erase i by ext; simp; tauto]
    exact (card_erase_add_one y).symm
  refine (norm_le_norm_sub_add _ (∫ x, W x * f x ∂μ)).trans ((add_le_add b (a u)).trans ?_)
  rw [← add_mul,← add_mul,r,pow_succ,mul_comm _ (2:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g (by positivity)) u.nn

end YMCS.Marked.Patch
end
