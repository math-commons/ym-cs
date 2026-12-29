import NearHaar
/-!
# Quantitative gauge weight on the near-identity link region
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace Near
open Matrix LocalDet
open scoped Matrix.Norms.L2Operator

open Vacuum Vacuum.Comparison
variable {u β : ℝ} {U : Field N} {k : ℤ}

lemma action (a : Close u U) :
    energy U ≤ 3 * BulkFree.volume N * (32 * (u⁻¹)^2) := by
  rw [← sum_mark,← places]
  have h (e : Place N) : mark true e U ≤ 32 * (u⁻¹)^2 := by
    obtain ⟨x,i⟩ := e
    refine (face_price U x (i+1) (i+2)).trans ?_
    linarith only [a (x,i+1),a (x,i+2),a (Torus.step x (i+1),i+2),a (Torus.step x (i+2),i+1)]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) fun e _ => h e)

lemma action_bound (a : Close u U) (b : 0 ≤ β) (p : Radius N β k u) :
    exp (-(3 * BulkFree.volume N)) ≤ Torus.gauge β U := by
  have t : 0 < u := zero_lt_one.trans_le p.one
  have e : β * (32*(u⁻¹)^2) ≤ 1 := by
    rw [inv_pow,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    nlinarith [p.one,p.coupling]
  rw [Torus.gauge,Real.exp_le_exp,neg_le_neg_iff]
  refine (mul_le_mul_of_nonneg_left (action a) b).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (BulkFree.volume_nn N)) e

lemma free_nonzero (N : Shape) (k : ℤ) : determinant k (1:Field N) ≠ 0 := by
  have t := (cap_unit (identity_cap N)).ne_zero
  unfold determinant
  exact pow_ne_zero _ (by split <;> simp [t])

lemma phase_cont (k : ℤ) : Continuous (phase (N:=N) k) := by
  have p : phase (N:=N) k = fun U => (determinant k (1:Field N))⁻¹ * determinant k U := by
    funext U
    rw [← phase_mul k U,inv_mul_cancel_left₀ (free_nonzero N k)]
  rw [p]
  exact continuous_const.mul (determinant_continuous k)

def relative (β : ℝ) (k : ℤ) (u : ℝ) (U : Field N) :=
  ((Torus.gauge β U * mask u U : ℝ) : ℂ) * phase k U

lemma relative_int (N : Shape) (β : ℝ) (k : ℤ) (u : ℝ) :
    Integrable (relative β k u) (prior N) :=
  ((Complex.continuous_ofReal.comp ((gauge_continuous β).mul (mask_cont u))).mul
    (phase_cont k)).integrable_of_hasCompactSupport (.of_compactSpace _)

lemma relative_re (b : 0 ≤ β) (p : Radius N β k u) (U : Field N) :
    exp (-(3 * BulkFree.volume N)) / 2 * mask u U ≤ (relative β k u U).re := by
  rw [relative,Complex.re_ofReal_mul]
  by_cases q : mask u U = 0
  · simp [q]
  have a := mask_support (zero_lt_one.trans_le p.one) q
  have t := mul_le_mul (action_bound a b p) (phase_re a p)
    (by norm_num) (show 0 ≤ Torus.gauge β U from (exp_pos _).le)
  linarith only [mul_le_mul_of_nonneg_right t (mask_lo u U)]

end Near

end SiteCut

#print axioms SiteCut.Near.action
#print axioms SiteCut.Near.action_bound
#print axioms SiteCut.Near.free_nonzero
#print axioms SiteCut.Near.phase_cont
#print axioms SiteCut.Near.relative_int
#print axioms SiteCut.Near.relative_re

end FiveBox
end YMCS.Marked.FiniteLevel
