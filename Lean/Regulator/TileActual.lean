import TileDigit
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Schur.Estimate YMCS.TreeQuotient.Wave
variable (k : ℕ+) (M : Shape)

def average : (Site (fine k M) → ℝ) →ₗ[ℝ] (Site M → ℝ) where
  toFun f y := (∑ r : Seeds k, f (start k y + four (d (fine k M)) r)) /
    Fintype.card (Seeds k)
  map_add' _ _ := by ext; simp only [Pi.add_apply,sum_add_distrib,add_div]
  map_smul' t f := by ext; simp [← mul_sum,mul_div_assoc]

lemma av_apply (f : Site (fine k M) → ℝ) (y : Site M) :
    average k M f y = (∑ r : Seeds k, f (start k y + four (d (fine k M)) r)) /
    Fintype.card (Seeds k) := rfl

/-- The actual sampling law of the compact prediction. -/
def actual : Blur M (fine k M) k.val where
  pos := k.property
  E := average k M
  one := by
    ext
    simp [av_apply]
  nonneg f h y := div_nonneg (sum_nonneg fun _ _ => h _) (Nat.cast_nonneg _)
  total f := by
    have e : Fintype.card (Seeds k) = k.val^3 * Fintype.card (Three k) := by
      change Fintype.card (Residue k × Three k) = _
      rw [Fintype.card_prod,digit_card]
    have v : (Fintype.card (Three k):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [av_apply,← sum_div,seed_sum,e,Nat.cast_mul,Nat.cast_pow]
    field_simp
  equiv i f := by
    funext y
    simp only [shift,av_apply,aligned]
    congr 1
    refine sum_congr rfl (fun _ _ => ?_)
    rw [add_right_comm]

end
end YMCS.Torus.Squares
