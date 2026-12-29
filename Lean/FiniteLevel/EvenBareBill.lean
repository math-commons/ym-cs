import EvenBareDense
/-!
# The absolute law pays the determinant normalization only on dense sets
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut

open Torus MeasureTheory Filter Real
open scoped Topology ComplexOrder
variable {N : Shape}

open LocalDet Vacuum.Forest
namespace Positive
variable {β t r D : ℝ} {k : ℤ} {a : ℝ → ℝ}


def overhead (k : ℤ) := 8*k.natAbs*log 26

lemma price_sq (N : Shape) (k : ℤ) :
    Mirror.price N k ^ 2 = exp (overhead k * BulkFree.volume N) := by
  rw [Mirror.exp_price,pow_two,← exp_add]
  unfold overhead
  congr 1
  ring

lemma paired_charge (h : Bad a r) (w : 0 ≤ β) (s : Pattern N) :
    pairedScore β k true a s ≤
      exp (overhead k*BulkFree.volume N) * exp (-(β*r*count s)) := by
  rw [pairedScore,paired_read,Complex.norm_real]
  have z (U : Field N) : 0 ≤ paired β k U * product true a s U :=
    mul_nonneg (paired_nonneg _ _ _) (prod_nn _ h.lo _ _)
  rw [Real.norm_of_nonneg (integral_nonneg z)]
  let B := exp (overhead k*BulkFree.volume N) * exp (-(β*r*count s))
  have e : (∫ _ : Field N, B ∂prior N) = B := by simp
  refine le_trans ?_ e.le
  refine integral_mono_of_nonneg (ae_of_all _ z)
    (integrable_const _) (ae_of_all _ fun U => ?_)
  have m := (Mirror.determinant_size N k).bound U
  have x := pow_le_pow_left₀ (norm_nonneg _) m 2
  rw [price_sq] at x
  change paired β k U * product true a s U ≤ B
  rw [paired,mul_comm (Torus.gauge _ _),mul_assoc]
  exact mul_le_mul x (all_cost h w s U)
    (mul_nonneg (gauge_pos _ _).le (prod_nn _ h.lo _ _)) (exp_pos _).le

theorem exponential (p : Prices 1 D) (h : Bad a r) (b : 1 ≤ β)
    (t₀ : t ≤ β*r)
    (u : 2*(overhead k+Mirror.bill k D β) ≤ β*r-t)
    (s : Pattern N) (g : Fintype.card (Site N) ≤ 2 * count s) :
    pairedScore β k true (boost t a) s ≤ Mirror.positive N β k := by
  rw [paired_scaled]
  refine (mul_le_mul_of_nonneg_left
    (paired_charge h (zero_le_one.trans b) s) (exp_pos _).le).trans ?_
  apply le_trans _ (Mirror.positive_lower N p b k)
  rw [← exp_add,← exp_add,Real.exp_le_exp]
  have z : BulkFree.volume N ≤ 2 * (count s:ℝ) := by unfold BulkFree.volume;exact_mod_cast g
  have nn : 0 ≤ BulkFree.volume N := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_left z (sub_nonneg.mpr t₀),
    mul_le_mul_of_nonneg_right u nn]

end Positive

#print axioms Positive.price_sq
#print axioms Positive.paired_charge
#print axioms Positive.exponential

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
