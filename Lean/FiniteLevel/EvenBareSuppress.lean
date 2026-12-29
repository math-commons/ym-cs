import EvenBareBill
import SoftCap
/-!
# Suppression of any fixed set of bad faces in the paired measure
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


theorem flags (l : EvenBox N) (p : Prices 1 D) (h : Bad a r) (b : 1 ≤ β)
    (t₀ : t ≤ β*r)
    (u : 2*(overhead k+Mirror.bill k D β) ≤ β*r-t)
    (S : Finset (Place N)) :
    (∫ U, paired β k U * (∏ e ∈ S, a (mark true e U)) ∂prior N) ≤
      exp (-(t*S.card)) * Mirror.positive N β k := by
  have v := paired_dense l β k (a:=boost t a) (continuous_const.mul h.cont)
    (fun x => mul_nonneg (exp_pos _).le (h.lo x)) (exponential p h b t₀ u)
    (indicator S)
  rw [paired_scaled,read_count,pairedScore,paired_read,Complex.norm_real,
    Real.norm_eq_abs] at v
  rw [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_comm]
  have f (U : Field N) : product true a (indicator S) U = ∏ e ∈ S, a (mark true e U) := by
    simp [product,atMark,indicator]
  simp_rw [f] at v
  exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le) v

theorem single (l : EvenBox N) (p : Prices 1 D) (hr : 0 < r) (b : 1 ≤ β)
    (t₀ : t ≤ β*r)
    (u : 2*(overhead k+Mirror.bill k D β) ≤ β*r-t)
    (e : Place N) :
    (∫ U, paired β k U * ramp r (mark true e U) ∂prior N) ≤
      exp (-t) * Mirror.positive N β k := by
  simpa using flags l p (ramp_bad hr) b t₀ u {e}

end Positive

#print axioms Positive.flags
#print axioms Positive.single

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
