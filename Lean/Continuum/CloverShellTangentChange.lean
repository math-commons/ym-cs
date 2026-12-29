import CloverShellTangentApart
/-! The cost of inserting one site can be measured against the smaller signed integral. -/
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

def Z (μ : Measure (ι → E)) (W : (ι → E) → ℂ) := ∫ x, W x ∂μ

lemma insertion (w : Integrable W μ) (a : Reads μ A W ‖Z μ W‖)
    (c : Price μ A H K) (e : ∀ x, W₁ x = W x * (H x + 1)) (u : Local S p f) :
    ‖(∫ x, W₁ x * f x ∂μ) - (∫ x, W x * f x ∂μ)‖ ≤
      ‖Z μ W‖ * K * 2^(S ∩ A).card * p := by
  have eq : (fun x => W₁ x * f x) =
      (fun x => (W*H*f) x + (W*f) x) := by
    funext x
    simp only [Pi.mul_apply,e,mul_add,mul_one,add_mul]
  change ‖(∫ x, W₁ x * f x ∂μ) - ∫ x, (W*f) x ∂μ‖ ≤ _
  rw [eq,integral_add (integrable_right (integrable_right w c.meas c.bound) u.meas u.bound)
    (integrable_right w u.meas u.bound),add_sub_cancel_right]
  exact c.acts w (norm_nonneg _) a u

lemma scalar_move (w : Integrable W μ) (a : Reads μ A W ‖Z μ W‖)
    (c : Price μ A H K) (e : ∀ x, W₁ x = W x * (H x + 1)) :
    ‖Z μ W₁ - Z μ W‖ ≤ ‖Z μ W‖ * K := by
  simpa [Z] using insertion w a c e Local.one

lemma lower_change (w : Integrable W μ) (a : Reads μ A W ‖Z μ W‖)
    (c : Price μ A H K) (e : ∀ x, W₁ x = W x * (H x + 1)) :
    ‖Z μ W‖ * (1-K) ≤ ‖Z μ W₁‖ := by
  linarith only [scalar_move w a c e,norm_sub_norm_le (Z μ W) (Z μ W₁),
    norm_sub_rev (Z μ W) (Z μ W₁)]

end YMCS.Marked.Patch
end
