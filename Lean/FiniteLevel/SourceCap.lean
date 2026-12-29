import SourcePattern
/-!
# Uniform signed replacement of product observables at no additional cost per link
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

open Near LocalDet Vacuum.Forest
def test (β : ℝ) (k : ℤ) (P : Field N → ℂ) :=
  ∫ U, density β k U * P U ∂prior N

def filtered (β : ℝ) (k : ℤ) (a : ℝ → ℝ) (P : Field N → ℂ) :=
  ∫ U, (density β k U * P U) * ↑(∏ e, (1 - a (mark true e U))) ∂prior N

lemma source_expansion (β : ℝ) (k : ℤ) {a : ℝ → ℝ} (h : Continuous a) (F : Sources N) :
    filtered β k a F.eval - test β k F.eval =
      ∑ s ∈ patterns N, (-1:ℂ)^s.card * sourceTerm β k a F s := by
  rw [erase_empty,card_empty,pow_zero,one_mul]
  have t : sourceTerm β k a F ∅ = test β k F.eval := by simp [test,sourceTerm]
  rw [t]
  apply congrArg (· - test β k F.eval)
  unfold filtered sourceTerm
  simp_rw [expand_product,mul_sum]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun s _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun U => ?_)
    dsimp only
    ring
  · intro s _
    have z : Continuous (fun U : Field N => ∏ e ∈ s, a (mark true e U)) :=
      continuous_finsetProd _ fun e _ => h.comp (mark_cont _ _)
    exact (((density_continuous β k).mul F.continuous).mul (continuous_const.mul
      (Complex.continuous_ofReal.comp z))).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem source_replace (d : EvenBox N) {D β r q : ℝ} {k : ℤ} {a : ℝ → ℝ}
    (p : Prices 1 D) (b : 1 ≤ β) (w : 0 ≤ margin β k)
    (h : q + need N β k D ≤ margin β k * r) (f : Bad a r) (F : Sources N) :
    ‖filtered β k a F.eval - test β k F.eval‖ ≤ residue q * ‖Z N β k‖ := by
  let t := q + log (BulkFree.volume N)
  have v : t + tax k D (scale N β k) ≤ margin β k * r := by
    rw [tax_eq N b]
    unfold t
    unfold need at h
    linarith only [h]
  rw [source_expansion β k f.cont,← budget_eq N]
  refine (norm_sum_le _ _).trans ?_
  have e (s : Finset (Place N)) :
      ‖(-1:ℂ)^s.card * sourceTerm β k a F s‖ ≤ exp (-(t * s.card)) * ‖Z N β k‖ := by
    simpa using source_pattern d p (radius N b k) (zero_le_one.trans b) w v f F s
  refine (sum_le_sum (s:=patterns N) fun s _ => e s).trans ?_
  rw [← sum_mul,pattern_sum]
  exact mul_le_mul_of_nonneg_right (budget_bound N t) (norm_nonneg _)

end SiteCut

#print axioms SiteCut.source_expansion
#print axioms SiteCut.source_replace

end FiveBox
end YMCS.Marked.FiniteLevel
