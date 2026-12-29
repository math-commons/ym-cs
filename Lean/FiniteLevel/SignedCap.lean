import CapExpansion
/-!
# A relative cap replacement bound on even boxes, for every fixed signed level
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

def budget (N : Shape) (t : ℝ) := exp (3 * BulkFree.volume N * exp (-t)) - 1

lemma pattern_sum (N : Shape) (t : ℝ) :
    ∑ s ∈ patterns N, exp (-(t * s.card)) = (1 + exp (-t))^(Fintype.card (Place N)) - 1 := by
  rw [erase_empty]
  have e := prod_one_add (s:=univ) (f:=fun _ : Place N => exp (-t))
  simp only [prod_const,card_univ] at e
  rw [e]
  simp only [card_empty,Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero]
  refine congrArg (· - 1) (sum_congr rfl fun s _ => ?_)
  rw [← Real.exp_nat_mul,mul_neg,mul_comm]

lemma budget_bound (N : Shape) (t : ℝ) :
    (1 + exp (-t))^(Fintype.card (Place N)) - 1 ≤ budget N t := by
  rw [budget,← places,Real.exp_nat_mul]
  exact sub_le_sub (pow_le_pow_left₀ (by positivity)
    (by rw [add_comm]; exact Real.add_one_le_exp _) _) le_rfl

variable {a : ℝ → ℝ} {D β u r t : ℝ} {k : ℤ}

theorem replacement (d : EvenBox N) (p : Prices 1 D) (v : Radius N β k u) (b : 0 ≤ β)
    (w : 0 ≤ margin β k) (h : t + tax k D u ≤ margin β k * r) (f : Bad a r) :
    ‖capped N β k a - Z N β k‖ ≤ budget N t * ‖Z N β k‖ := by
  refine (compare_cap N β k f.cont).trans ?_
  refine (sum_le_sum (s:=patterns N) fun s _ => signed_pattern d p v b w h f s).trans ?_
  rw [← sum_mul,pattern_sum]
  exact mul_le_mul_of_nonneg_right (budget_bound N t) (norm_nonneg _)

theorem relative_cap (d : EvenBox N) (p : Prices 1 D) (v : Radius N β k u) (b : 0 ≤ β)
    (w : 0 ≤ margin β k) (h : t + tax k D u ≤ margin β k * r) (f : Bad a r) :
    ‖capped N β k a / Z N β k - 1‖ ≤ budget N t := by
  have e := partition_pos d p b v
  rw [div_sub_one (norm_pos_iff.mp e),norm_div,div_le_iff₀ e]
  exact replacement d p v b w h f

end SiteCut

#print axioms SiteCut.pattern_sum
#print axioms SiteCut.budget_bound
#print axioms SiteCut.replacement
#print axioms SiteCut.relative_cap

end FiveBox
end YMCS.Marked.FiniteLevel
