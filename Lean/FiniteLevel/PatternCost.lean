import PatternScale
/-!
# Pay the normalization cost only for a dense pattern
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

open LocalDet BulkFree
variable {a : ℝ → ℝ} {r β m : ℝ} {k : ℤ}

theorem score_cost (h : Bad a r) (w : 0 ≤ margin β k)
    (p : ∀ i, m ≤ ((N i).val:ℝ)) (s : Pattern N) :
    score β k true a s ≤ reserve N k m * exp (-(margin β k * r * count s)) := by
  unfold score amplitude
  refine (norm_integral_le_integral_norm _).trans ?_
  let b := reserve N k m * exp (-(margin β k * r * count s))
  have e : (∫ _ : Field N, b ∂prior N) = b := by simp
  refine le_trans ?_ e.le
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (integrable_const _) (ae_of_all _ fun U => ?_)
  change ‖determinant k U * ↑(weighted β true a s U)‖ ≤ b
  rw [weighted,Complex.ofReal_mul,← mul_assoc,mul_comm (determinant k U),← density,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (prod_nn _ h.lo _ _)]
  refine (mul_le_mul_of_nonneg_right (bare_density U p β k) (prod_nn _ h.lo _ _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (all_cost h w s U) (reserve_nn N k m)

theorem pattern_cost (l : EvenBox N) (h : Bad a r) (w : 0 ≤ margin β k)
    (p : ∀ i, m ≤ ((N i).val:ℝ)) {t : ℝ} (a' : t ≤ margin β k * r)
    (b : reserve N k m * exp (-(margin β k * r - t) * (BulkFree.volume N / 2)) ≤ ‖Z N β k‖)
    (s : Pattern N) :
    score β k true a s ≤ exp (-(t * count s)) * ‖Z N β k‖ := by
  have f (u : Pattern N) (j : Fintype.card (Site N) ≤ 2 * count u) :
      score β k true (boost t a) u ≤ ‖Z N β k‖ := by
    rw [scaled_score]
    refine (mul_le_mul_of_nonneg_left (score_cost h w p u) (exp_pos _).le).trans
      (le_trans ?_ b)
    rw [mul_left_comm,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (reserve_nn _ _ _)
    have z : BulkFree.volume N ≤ 2 * (count u:ℝ) := by unfold BulkFree.volume; exact_mod_cast j
    nlinarith [mul_nonneg (sub_nonneg.mpr a') (sub_nonneg.mpr z)]
  have v := reduce_dense l β k (a:=boost t a) (continuous_const.mul h.cont)
    (fun x => mul_nonneg (exp_pos _).le (h.lo x)) f s
  rw [scaled_score] at v
  rw [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact v

end SiteCut

#print axioms SiteCut.score_cost
#print axioms SiteCut.pattern_cost

end FiveBox
end YMCS.Marked.FiniteLevel
