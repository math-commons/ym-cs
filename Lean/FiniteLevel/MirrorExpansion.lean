import MirrorSuppression
/-!
# The only remaining volume term in the cutoff price is the counting cost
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

open Layer

def budgetAt (N : Shape) (k : ℤ) (D β : ℝ) := toll k D β + log (BulkFree.volume N)

theorem replace (d : EvenBox N) {D β r q : ℝ} {k : ℤ} {a : ℝ → ℝ}
    (p : Prices 1 D) (b : 1 ≤ β) (w : 0 ≤ margin β k)
    (h : q + budgetAt N k D β ≤ margin β k * r) (f : Bad a r) (L : List (Layer N i)) (F : Sources N) :
    ‖filtered β k a (fun U => Layer.eval L U * F.eval U) - test β k (fun U => Layer.eval L U * F.eval U)‖ ≤ residue q * ‖Z N β k‖ := by
  let t := q + log (BulkFree.volume N)
  have v : t + toll k D β ≤ margin β k * r := by
    unfold t
    unfold budgetAt at h
    linarith only [h]
  rw [expand β k f.cont,← budget_eq N]
  refine (norm_sum_le _ _).trans ?_
  have e (s : Finset (Place N)) :
      ‖(-1:ℂ)^s.card * term β k a L F s‖ ≤ exp (-(t * s.card)) * ‖Z N β k‖ := by
    simpa using Mirror.suppression d p b w v f L F s
  refine (sum_le_sum (s:=patterns N) fun s _ => e s).trans ?_
  rw [← sum_mul,pattern_sum]
  exact mul_le_mul_of_nonneg_right (budget_bound N t) (norm_nonneg _)

variable {r q D : ℝ}

lemma criterion (d : EvenBox N) (p : Prices 1 D) (b : 1 ≤ β) (w : 0 ≤ margin β k)
    (h : q + budgetAt N k D β ≤ margin β k * r) {a : ℝ → ℝ} (f : Bad a r) :
    ‖capped N β k a / Z N β k - 1‖ ≤ residue q := by
  have z := lt_of_lt_of_le (exp_pos _) (signed_lower d p b k)
  rw [div_sub_one (norm_pos_iff.mp z),norm_div,div_le_iff₀ z]
  have e := Mirror.replace d p b w h f ([] : List (Layer N 2)) (unitSources N)
  simpa only [filtered,test,Layer.nil,unitSources,Sources.eval,prod_const_one,one_mul,mul_one,
    capped,inserted,Z] using e

#print axioms replace
#print axioms criterion

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
