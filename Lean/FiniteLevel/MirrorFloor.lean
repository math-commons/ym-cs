import MirrorMask
/-!
# The paired integral has a volume-independent free-energy cost per site
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}

variable {D : ℝ}
def constant (k : ℤ) (D : ℝ) :=
    3 + 3*D + 9*log 240 + 4*k.natAbs*log 2

def bill (k : ℤ) (D β : ℝ) := constant k D + (9/2)*log β

lemma region (b : 1 ≤ β) (k : ℤ) (U : Field N) :
    (exp (-(3 * BulkFree.volume N)) * exp (-(4*k.natAbs*log 2) * BulkFree.volume N)) *
      mask (width β) U ≤ paired β k U := by
  by_cases h : mask (width β) U = 0
  · rw [h,mul_zero]
    exact paired_nonneg _ _ _
  have e := mask_support (width_pos b) h
  refine (mul_le_of_le_one_right (by positivity) (mask_hi _ _)).trans ?_
  exact mul_le_mul (action_le b e) (floor_level (good b e) k)
    (exp_pos _).le (gauge_pos _ _).le

theorem positive_lower (N : Shape) (p : Prices 1 D) (b : 1 ≤ β) (k : ℤ) :
    exp (-(bill k D β * BulkFree.volume N)) ≤ positive N β k := by
  have h := mask_cost N p (show 1 ≤ width β by linarith [width_ge b])
  have g : Integrable (mask (width β)) (prior N) := (mask_cont (N:=N) (width β)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have u := integral_mono (g.const_mul _) (paired_integrable β k) (region (N:=N) b k)
  rw [integral_const_mul] at u
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (by positivity)).trans u)
  rw [← Real.exp_add,← Real.exp_add]
  rw [bill,constant,width,Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (zero_lt_one.trans_le b)).ne',
    Real.log_sqrt (zero_le_one.trans b)]
  exact le_of_eq (by congr 1; ring)

#print axioms region
#print axioms positive_lower

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
