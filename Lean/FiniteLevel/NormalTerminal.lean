import NormalEnvelope
/-!
# The main constant survives complex normalization, only the discarded error pays the volume price
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Normal

open MeasureTheory
variable {ι : Type*} [Fintype ι] {b : ι → ℂ}


open Real

theorem leading {K B ε : ℝ} (hk : 1 ≤ K) (he : 0 ≤ ε)
    (h : ∀ i, (b i).re = 1) (u : ∀ i, ‖b i‖ ≤ K)
    {f : (ι → ℝ) → ℂ} (hf : Integrable (fun x => f x * weight b x))
    (P : Test ι) (z : ℂ)
    (e : ∀ x, ‖f x - P.eval (place 1 x)‖ * bell 1 x ≤ ε * bell (1/2) x)
    (d : ∀ x, ‖P.eval (place (scale b) x) - z‖ * bell 1 x ≤
        B * bell 1 x + ε * bell (1/2) x) :
    ‖mean b f - z‖ ≤ B + 2*ε*(√(2*K))^Fintype.card ι := by
  have pos (i : ι) : 0 < (b i).re := by rw [h i]; exact zero_lt_one
  have po : ∀ i, ((1:ι → ℂ) i).re = 1 := fun _ => rfl
  have p1 (i : ι) : 0 < ((1:ι → ℂ) i).re := one
  have j : Integrable (fun x : ι → ℝ => ε * bell (1/2) x) :=
    (bell_int (by norm_num : (0:ℝ) < 1/2)).const_mul _
  have k : Integrable (fun x : ι → ℝ => B * bell 1 x) :=
    (bell_int zero_lt_one).const_mul _
  have q := error (b := b) pos P (g := fun _ => z)
    hf ((weight_int p1).const_mul _) j (k.add j)
    (fun x => by rw [weight_abs h]; exact e x)
    (fun x => by rw [weight_abs po]; exact d x)
  rw [constant _ p1] at q
  have a := mul_le_mul_of_nonneg_left (price_top pos u) he
  have g := mul_le_mul_of_nonneg_left
    (price_top p1 (K := K) (fun _ => by simpa using hk)) he
  simp only [Pi.add_apply,integral_add k j,integral_const_mul] at q
  rw [total,add_div, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (denom_ne p1))] at q
  rw [← mul_div_assoc] at a g
  linarith only [q,a,g]

#print axioms leading

end YMCS.Normal
