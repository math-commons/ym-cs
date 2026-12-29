import SoftCap
/-!
# The threshold can decrease as log beta over beta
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

open LocalDet
def threshold (β : ℝ) := 200 * log β / β
def penalty (β : ℝ) := ramp (threshold β)
def accuracy (β : ℝ) := 10 * log β

lemma threshold_pos {β : ℝ} (h : 1 < β) : 0 < threshold β :=
  div_pos (mul_pos (by norm_num) (Real.log_pos h)) (zero_lt_one.trans h)

lemma threshold_zero : Tendsto threshold atTop (𝓝 0) := by
  have p : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  unfold threshold
  simpa [mul_div_assoc] using p.const_mul 200

lemma accuracy_top : Tendsto accuracy atTop atTop :=
  Real.tendsto_log_atTop.const_mul_atTop (by norm_num)

lemma eventual_cap : ∀ᶠ β in atTop, ∀ (N : Shape) (U : Field N),
    admitted (threshold β) U ≠ 0 → Cap (1/30) U := by
  filter_upwards [eventually_gt_atTop 1,
    threshold_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < (1/30)^2 / 4))] with β a b
  exact fun _ _ h => admitted_cap (threshold_pos a) (by norm_num) (by linarith) h

lemma margin_grows (k : ℤ) : ∀ᶠ β in atTop, 195*log β ≤ margin β k * threshold β := by
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop
    (40 * (k.natAbs:ℝ) * curvatureCost)] with β h a
  rw [threshold,← mul_div_assoc,le_div_iff₀ (zero_lt_one.trans h),margin]
  linarith only [mul_le_mul_of_nonneg_right a (Real.log_pos h).le]

lemma sufficient (k : ℤ) (D C : ℝ) :
    ∀ᶠ β in atTop, ∀ N : Shape, log (BulkFree.volume N) ≤ C + 3*log β →
      accuracy β + need N β k D ≤ margin β k * threshold β := by
  filter_upwards [margin_grows k,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop ((constantTax k D + 55*C)/2))] with β h v
  intro N b
  unfold accuracy need
  linarith only [h,b,v]

end SiteCut

#print axioms SiteCut.threshold_pos
#print axioms SiteCut.threshold_zero
#print axioms SiteCut.accuracy_top
#print axioms SiteCut.eventual_cap
#print axioms SiteCut.margin_grows
#print axioms SiteCut.sufficient

end FiveBox
end YMCS.Marked.FiniteLevel
