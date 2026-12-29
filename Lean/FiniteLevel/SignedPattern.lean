import NearLower
/-!
# Relative exponential tails for arbitrary continuous plaquette patterns in the signed integral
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

open LocalDet Near Vacuum.Forest

def tax (k : ℤ) (D u : ℝ) := 2 * (loss D u + k.natAbs * windingCost)

variable {D β u r t : ℝ} {k : ℤ} {a : ℝ → ℝ}

lemma tax_nn (p : Prices 1 D) (v : Radius N β k u) : 0 ≤ tax k D u := by
  have e := p.price
  have f := Real.log_nonneg v.one
  have z := winding_pos
  unfold tax Near.loss
  positivity

theorem pay (d : EvenBox N) (p : Prices 1 D) (v : Radius N β k u) (b : 0 ≤ β)
    (h : t + tax k D u ≤ margin β k * r) :
    reserve N k 0 * exp (-(margin β k * r - t) * (BulkFree.volume N / 2)) ≤ ‖Z N β k‖ := by
  refine le_trans ?_ (partition_lower d p b v)
  rw [reserve,mul_assoc,← Real.exp_add,winding,mul_zero,Real.exp_zero,mul_one]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  rw [tax] at h
  unfold BulkFree.volume
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (Fintype.card (Site N)) :
    (0:ℝ) ≤ _)]

def inserted (β : ℝ) (k : ℤ) (a : ℝ → ℝ) (S : Finset (Place N)) :=
  ∫ U, density β k U * ↑(∏ e ∈ S, a (mark true e U)) ∂prior N

def indicator (S : Finset (Place N)) : Pattern N := fun e => decide (e ∈ S)

lemma read_count (S : Finset (Place N)) : count (indicator S) = S.card := by
  have h (e) : (indicator S e).toNat = if e ∈ S then 1 else 0 := by
    by_cases j : e ∈ S <;> simp [indicator,j]
  simp [count,h]

lemma read_score (β : ℝ) (k : ℤ) (a : ℝ → ℝ) (S : Finset (Place N)) :
    score β k true a (indicator S) = ‖inserted β k a S‖ := by
  unfold score amplitude inserted
  apply congrArg norm
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp [weighted,product,atMark,indicator,density,mul_assoc,mul_left_comm]

theorem signed_pattern (d : EvenBox N) (p : Prices 1 D) (v : Radius N β k u) (b : 0 ≤ β)
    (w : 0 ≤ margin β k) (h : t + tax k D u ≤ margin β k * r) (f : Bad a r)
    (S : Finset (Place N)) :
    ‖inserted β k a S‖ ≤ exp (-(t * S.card)) * ‖Z N β k‖ := by
  have e : t ≤ margin β k * r := (le_add_of_nonneg_right (tax_nn p v)).trans h
  simpa only [read_score,read_count] using
    (pattern_cost d f w (fun _ => Nat.cast_nonneg _) e (pay d p v b h) (indicator S))

end SiteCut

#print axioms SiteCut.tax_nn
#print axioms SiteCut.pay
#print axioms SiteCut.read_count
#print axioms SiteCut.read_score
#print axioms SiteCut.signed_pattern

end FiveBox
end YMCS.Marked.FiniteLevel
