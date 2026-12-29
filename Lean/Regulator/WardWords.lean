import Rebase
import SeriesAction

namespace YMCS.Ward
open Finset Metric
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

/- Coefficientwise product estimates before any sum over words.
All slots may use the same row, including terms on a one-site torus. -/

variable {Y J L : Type*} [PseudoMetricSpace Y] [Finite Y] (p : J → Y)
    {r : ℝ} (hr : 0 ≤ r) {U : Set Y} {b : L → Y} (s : Finset L)
    (c : ℂ) (T S : L → Series J) {a d : ℝ}

theorem loss (ω : Weight (J →₀ ℕ)) (A B : Series J) :
    cost ω (A - B) ≤ cost ω A + cost ω B := by
  simpa only [abs_neg,abs_one,neg_one_smul,one_mul,sub_eq_add_neg] using
    (addCost ω A ((-1:ℝ) • B)).trans_eq (congrArg (cost ω A + ·) (scaleCost ω B (-1)))

include hr
theorem monomial (h : ∀ i ∈ s, b i ∈ U)
    (hT : ∀ i ∈ s, cost (w p hr {b i}) (T i) ≤ a) (ha : 0 ≤ a) :
    cost (w p hr U) (atom 0 c * ∏ i ∈ s, T i) ≤
      Real.exp (r * diam U) * ‖c‖ * a ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,mul_one,card_empty,pow_zero,mul_one,atomCost]
    simp [w]
  | @insert i s hi ih =>
    have sb := subset_insert i s
    have step := ih (fun j hj => h j (sb hj)) (fun j hj => hT j (sb hj))
    rw [prod_insert hi,mul_comm (T i),← mul_assoc,card_insert_of_notMem hi,pow_succ,← mul_assoc]
    have mem := mem_insert_self i s
    exact (attach p hr (h i mem) _ _).trans
      (mul_le_mul step (hT i mem) (nonneg _ _) (by positivity))

theorem telescope (h : ∀ i ∈ s, b i ∈ U)
    (hT : ∀ i ∈ s, cost (w p hr {b i}) (T i) ≤ a)
    (hS : ∀ i ∈ s, cost (w p hr {b i}) (S i) ≤ a)
    (hD : ∀ i ∈ s, cost (w p hr {b i}) (T i - S i) ≤ d)
    (ha : 0 < a) (hd : 0 ≤ d) :
    cost (w p hr U) (atom 0 c * ∏ i ∈ s, T i - atom 0 c * ∏ i ∈ s, S i) ≤
      Real.exp (r * diam U) * ‖c‖ * a ^ s.card * (s.card * d / a) := by
  induction s using Finset.induction_on with
  | empty => simp [zeroCost]
  | @insert i s hi ih =>
    have sb := subset_insert i s
    have old := ih (fun j hj => h j (sb hj)) (fun j hj => hT j (sb hj))
      (fun j hj => hS j (sb hj)) (fun j hj => hD j (sb hj))
    have head := monomial p hr s c T (fun j hj => h j (sb hj))
      (fun j hj => hT j (sb hj)) ha.le
    let X := atom (0 : J →₀ ℕ) c * ∏ j ∈ s, T j
    let Z := atom (0 : J →₀ ℕ) c * ∏ j ∈ s, S j
    rw [prod_insert hi,prod_insert hi,mul_comm (T i),mul_comm (S i),
      ← mul_assoc,← mul_assoc,card_insert_of_notMem hi,pow_succ,Nat.cast_add,Nat.cast_one]
    have mem := mem_insert_self i s
    rw [show X * T i - Z * S i = X * (T i - S i) + (X-Z) * S i by ring]
    refine (addCost _ _ _).trans ((add_le_add
      ((attach p hr (h i mem) _ _).trans
        (mul_le_mul head (hD i mem) (nonneg _ _) (by positivity)))
      ((attach p hr (h i mem) _ _).trans
        (mul_le_mul old (hS i mem) (nonneg _ _) (by positivity)))).trans_eq ?_)
    field_simp
    ring

end
end YMCS.Ward
