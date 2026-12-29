import CellWords
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

variable [Fintype I]

def L (f : I → ℝ) := √(∑ x, f x ^ 2)

lemma nn (f : I → ℝ) : 0 ≤ L f := sqrt_nonneg _

lemma square (f : I → ℝ) : (L f)^2 = ∑ x, f x ^ 2 :=
  sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))

lemma triangle (f g : I → ℝ) : L (f+g) ≤ L f + L g := by
  have x := nn f
  have y := nn g
  apply le_of_sq_le_sq _ (by positivity)
  have a : ∑ i, f i * g i ≤ L f * L g := Real.sum_mul_le_sqrt_mul_sqrt _ f g
  rw [square,add_sq,square,square]
  simp only [Pi.add_apply,add_sq,mul_assoc,sum_add_distrib,← mul_sum]
  linarith only [a]

lemma minus (f g : I → ℝ) : L (f-g) ≤ L f + L g := by
  rw [sub_eq_add_neg]
  exact (triangle _ _).trans_eq (by simp [L])

lemma length_sum (s : Finset J) (f : J → I → ℝ) :
    L (∑ i ∈ s, f i) ≤ ∑ i ∈ s, L (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [L]
  | insert i t h ih =>
    rw [sum_insert h,sum_insert h]
    exact (triangle _ _).trans (add_le_add le_rfl ih)

def shift (v : Site M) (f : Site M → ℝ) := fun x => f (x+v)

theorem shift_iso (v : Site M) (f : Site M → ℝ) : L (shift v f) = L f := by
  unfold L shift
  exact congrArg Real.sqrt (Equiv.sum_comp (Equiv.addRight v) (fun x => f x ^ 2))

end
end YMCS.Torus.Squares
