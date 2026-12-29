import SourceResponse
/-!
# One shrinkage rate for all clover orders up to a fixed maximum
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

namespace MomentCap
open LocalDet Near Vacuum.Forest

def radiusAt (m : ℕ) (β : ℝ) := (200 + 8*(m:ℝ)) * log β / β
def request (n : ℕ) (β : ℝ) := ((4*n+2:ℕ):ℝ) * log β

lemma radius_pos (m : ℕ) {β : ℝ} (b : 1 < β) : 0 < radiusAt m β :=
  div_pos (mul_pos (by positivity) (Real.log_pos b)) (zero_lt_one.trans b)

lemma radius_zero (m : ℕ) : Tendsto (radiusAt m) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  unfold radiusAt
  simpa [mul_div_assoc] using h.const_mul (200 + 8*(m:ℝ))

lemma request_top (n : ℕ) : Tendsto (request n) atTop atTop :=
  Real.tendsto_log_atTop.const_mul_atTop (by positivity)

lemma eventual (m : ℕ) : ∀ᶠ β in atTop, ∀ (N : Shape) (U : Field N),
    admitted (radiusAt m β) U ≠ 0 → Cap (1/30) U := by
  filter_upwards [eventually_gt_atTop 1,
    (radius_zero m).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < (1/30)^2 / 4))] with β a b
  exact fun _ _ h => admitted_cap (radius_pos m a) (by norm_num) (by linarith) h

lemma payment {m n : ℕ} (v : n ≤ m) (k : ℤ) (D C : ℝ) :
    ∀ᶠ β in atTop, ∀ N : Shape, log (BulkFree.volume N) ≤ C + 3*log β →
      request n β + need N β k D ≤ margin β k * radiusAt m β := by
  filter_upwards [sufficient k D C,eventually_gt_atTop 1,
    eventually_ge_atTop (2*(k.natAbs:ℝ)*curvatureCost)] with β h z w
  intro N e
  have a := Real.log_pos z
  have j : 0 < β := zero_lt_one.trans z
  have t : 4*(n:ℝ)*log β ≤ margin β k * (8*(m:ℝ)*log β / β) := by
    rw [← mul_div_assoc,le_div_iff₀ j,margin]
    have d : (n:ℝ)*log β ≤ m*log β := mul_le_mul_of_nonneg_right (by exact_mod_cast v) a.le
    linarith only [mul_le_mul_of_nonneg_right d j.le,
      mul_le_mul_of_nonneg_right w (show 0 ≤ (m:ℝ)*log β by positivity)]
  rw [radiusAt,add_mul,add_div,mul_add]
  have f := h N e
  unfold request
  push_cast
  unfold accuracy threshold at f
  linarith only [a,t,f]

end MomentCap

end SiteCut

#print axioms SiteCut.MomentCap.radius_pos
#print axioms SiteCut.MomentCap.radius_zero
#print axioms SiteCut.MomentCap.request_top
#print axioms SiteCut.MomentCap.eventual
#print axioms SiteCut.MomentCap.payment

end FiveBox
end YMCS.Marked.FiniteLevel
