import SourceFugacity
/-!
# Summing all nonempty subsets with bounded spatial spectators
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
open Torus.WilsonLoop.Time.Ribbon Layer
namespace Perturb
variable {D c r : ℝ} {u : C(ℝ,ℂ)} {S : Finset (Place N)} {z : ℂ}

open Torus.WilsonLoop.Time

def total (S : Finset (Place N)) (z : ℂ) : Ribbon.Weight N :=
  ∏ e ∈ S, (1 + osc (diffExp z) e)

lemma total_apply (S : Finset (Place N)) (z : ℂ) (U : Field N) :
    total S z U = Complex.exp (z * ↑(∑ e ∈ S, mark true e U)) := by
  rw [total,ContinuousMap.prod_apply,Complex.ofReal_sum,mul_sum,Complex.exp_sum]
  refine prod_congr rfl fun e _ => ?_
  simp [osc,diffExp]

lemma span_cost (S : Finset (Place N)) (r : ℝ) :
    ∑ T ∈ S.powerset.erase ∅, r^T.card = (1+r)^S.card - 1 := by
  have e : (∅ : Finset (Place N)) ∈ S.powerset := by simp
  have f := prod_one_add (f:=fun _ : Place N => r) S
  simp only [prod_const] at f
  rw [sum_erase_eq_sub e,← f,card_empty,pow_zero]

lemma span_delta (S : Finset (Place N)) (z : ℂ) :
    total S z - 1 =
      ∑ T ∈ S.powerset.erase ∅, ∏ e ∈ T, osc (diffExp z) e := by
  have e : (∅ : Finset (Place N)) ∈ S.powerset := by simp
  rw [sum_erase_eq_sub e,prod_empty,total,prod_one_add]

theorem change_bound (d : EvenBox N) (b : 4 ≤ β) (p : Prices 1 D)
    (w : Funded N β k D c) (hr : 0 < r) (a : r ≤ 1) (h : ‖z‖ ≤ r * (β/2))
    (S : Finset (Place N)) :
    Controlled β k ((1+r*(exp c * 4))^S.card - 1) (total S z - 1) := by
  intro L
  rw [span_delta,mul_sum,map_sum,← span_cost]
  exact (norm_sum_le _ _).trans (sum_le_sum fun T _ => pieces d b p w hr a h T L)

#print axioms total_apply
#print axioms span_cost
#print axioms span_delta
#print axioms change_bound

end Perturb

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
