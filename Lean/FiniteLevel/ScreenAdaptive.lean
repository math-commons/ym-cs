import ScreenGrow
/-!
# A volume-dependent order that works simultaneously on all even boxes
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Layer
open LocalDet Near Vacuum.Forest MomentCap
variable {β α C D : ℝ} {k : ℤ} {m n : ℕ}
variable {I : Type} {f : Filter I} {W : I → Shape} {b : I → ℝ}

def extra (N : Shape) (β : ℝ) := ⌈7 * log (BulkFree.volume N) / log β⌉₊
def order (n : ℕ) (N : Shape) (β : ℝ) := n + extra N β
def adjusted (n : ℕ) (N : Shape) (β : ℝ) := radiusAt (order n N β) β

lemma extra_bounds (N : Shape) (u : 1 < β) :
    7 * log (BulkFree.volume N) ≤ (extra N β:ℝ) * log β ∧
    (extra N β:ℝ) * log β ≤ 7 * log (BulkFree.volume N) + log β := by
  have t := Real.log_pos u
  have a := Real.log_nonneg (volume_ge N)
  constructor
  · exact (div_le_iff₀ t).mp (Nat.le_ceil _)
  have h := (Nat.ceil_lt_add_one (show 0 ≤ 7 * log (BulkFree.volume N) / log β by positivity)).le
  have r := (sub_le_iff_le_add.mpr h)
  unfold extra
  linarith only [(le_div_iff₀ t).mp r]

lemma adjusted_le (n : ℕ) (N : Shape) (u : 1 < β) :
    adjusted n N β ≤ radiusAt (n+1) β + 56 * (log (BulkFree.volume N) / β) := by
  unfold adjusted order radiusAt
  push_cast
  rw [← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (zero_lt_one.trans u).le
  linarith only [(extra_bounds N u).2]

lemma adjusted_payment (k : ℤ) (D : ℝ) (n : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∀ N : Shape, request n β + need N β k D ≤
      margin β k * adjusted n N β := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    eventually_ge_atTop (56*(k.natAbs:ℝ)*curvatureCost),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (constantTax k D))] with β u w e
  intro N
  have a := Real.log_pos u
  have p := zero_lt_one.trans u
  have t := (extra_bounds N u).1
  have j : (55/56) * β ≤ margin β k := by unfold margin; linarith only [w]
  apply le_trans _ (mul_le_mul_of_nonneg_right j (radius_pos (order n N β) u).le)
  rw [radiusAt,← mul_div_assoc]
  rw [show 55/56 * β * ((200+8*(order n N β:ℝ)) * log β) / β =
    55/56 * ((200+8*(order n N β:ℝ)) * log β) by field_simp]
  unfold order need request
  push_cast
  linarith only [t,e,a,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) a.le]

#print axioms extra_bounds
#print axioms adjusted_le
#print axioms adjusted_payment

end Layer

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
