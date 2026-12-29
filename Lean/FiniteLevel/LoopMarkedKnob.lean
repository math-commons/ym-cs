import LoopMarkedRatio

/-!
# A common multiplier on a class of letters extracts a second small factor
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.Occurrence YMCS.AbsoluteSeries YMCS.LocalRoot YMCS.RootError


variable {α : Type} (R : α → Prop) (z : ℂ) (v : α → ℂ) (m : α →₀ ℕ)

def gate (a : α) := (if R a then z else 1) * v a

def hits := ∑ a ∈ m.support, if R a then m a else 0

def earn (d : ℕ) : ℂ := z^d - (0:ℂ)^d

lemma gate_power :
    Occurrence.power (gate R z v) m = z^(hits R m) * Occurrence.power v m := by
  unfold Occurrence.power gate hits Finsupp.prod
  rw [← prod_pow_eq_pow_sum,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : R i <;> simp [h,mul_pow]

lemma earn_bound (hz : ‖z‖ ≤ 1) (d : ℕ) : ‖earn z d‖ ≤ ‖z‖ := by
  cases d with
  | zero => simp [earn]
  | succ d =>
    rw [earn,zero_pow (Nat.succ_ne_zero d),sub_zero,norm_pow,pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

lemma gate_bound (hz : ‖z‖ ≤ 1) (a : α) : ‖gate R z v a‖ ≤ ‖v a‖ := by
  unfold gate
  rw [norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  split
  · exact hz
  exact norm_one.le

#print axioms gate_power
#print axioms earn_bound
#print axioms gate_bound
end YMCS.Torus.WilsonLoop.Marked
