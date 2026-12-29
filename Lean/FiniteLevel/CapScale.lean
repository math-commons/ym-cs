import SignedCap
/-!
# The per-site normalization cost grows at most logarithmically in coupling and volume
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

open Near LocalDet
open LocalDet.BulkFree (volume)

def coefficient (k : ℤ) : ℝ := 32 + 384*k.natAbs*4^3
def scale (N : Shape) (β : ℝ) (k : ℤ) := coefficient k * β * (BulkFree.volume N)^3

lemma coefficient_ge (k : ℤ) : 32 ≤ coefficient k := by
  unfold coefficient
  exact le_add_of_nonneg_right (by positivity)

lemma volume_cube (N : Shape) : 1 ≤ (BulkFree.volume N)^3 :=
  one_le_pow₀ (volume_ge N)

lemma radius (N : Shape) {β : ℝ} (b : 1 ≤ β) (k : ℤ) : Radius N β k (scale N β k) := by
  have a := coefficient_ge k
  have c : 32 * β ≤ scale N β k :=
    (mul_le_mul_of_nonneg_right a (zero_le_one.trans b)).trans
      (le_mul_of_one_le_right (mul_nonneg (by linarith) (zero_le_one.trans b)) (volume_cube N))
  refine ⟨by linarith,c,?_⟩
  rw [BulkFree.size_volume,mul_pow,scale,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 32)).trans
      (le_mul_of_one_le_right (by positivity) b)) (BulkFree.volume_nn N |> fun h => pow_nonneg h _)

def constantTax (k : ℤ) (D : ℝ) := tax k D (coefficient k)

lemma tax_eq (N : Shape) {β : ℝ} (b : 1 ≤ β) (k : ℤ) (D : ℝ) :
    tax k D (scale N β k) =
      constantTax k D + 18*log β + 54*log (BulkFree.volume N) := by
  have z := zero_lt_one.trans_le b
  have p := zero_lt_one.trans_le (volume_ge N)
  have e : 0 < coefficient k := by linarith [coefficient_ge k]
  unfold constantTax tax Near.loss scale
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul e.ne' z.ne',Real.log_pow]
  ring

end SiteCut

#print axioms SiteCut.coefficient_ge
#print axioms SiteCut.volume_cube
#print axioms SiteCut.radius
#print axioms SiteCut.tax_eq

end FiveBox
end YMCS.Marked.FiniteLevel
