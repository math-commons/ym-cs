import WSignalStock
/-!
# An explicit second-order signal after the Wilson self rates are removed
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

namespace PairSum
variable {m n h : ℕ} {d : ℕ+}
    (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (p : Panel.Rule n) (R : Fin h → MatrixAt n)
    (w : ∀ i j : Fin n, Choice p i j)

variable {L T H : ℝ} (l : 0 ≤ L) (t : 0 ≤ T)
    (z : ∀ u, symmetric (R u) ∧ ∀ j, ∑ i, |R u j i| ≤ L)
    (c : ∀ x, timeHalo p R w x ≤ T)
    (leak : crossSum p R w ≤ H) (small : coefficient d*H ≤ 1)
    (m₀ : Price g 1 p R w) (u₀ : Orthogonal p w g R)

def exchangeSecond :=
  (1/2:ℝ) • Panel.decode p (Panel.factor d) (Panel.labels g) 1 ((exchangeSeries g p R w)^2)

lemma price_mono {D B M A X : ℝ} (u : 0 ≤ D) (v : D ≤ B) (y : 0 ≤ M)
    (a : 0 ≤ A) (f : 0 ≤ X) :
    Rod.externalPrice D M X A ≤ Rod.externalPrice B M X A := by
  have j := sub_nonneg.mpr (Real.one_le_exp a)
  have b := u.trans v
  unfold Rod.externalPrice Rod.priceTwo
  exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr v) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul (by gcongr)
      (Real.exp_le_exp.mpr v) (Real.exp_pos _).le (by positivity)) (by norm_num))

include l t z c leak small m₀ u₀ in
theorem cleared {G : Series (Fin m)} {A : ℝ} (a : ‖G‖ ≤ A) :
    ‖(Real.exp (rate p R w) : ℂ) * Panel.ruleAt g p 1
      (exp (∑ u, polynomial (Panel.labels g) (R u)) * exp G) -
      (p.fn 1 + exchangeSecond g p R w)‖ ≤
    Rod.externalPrice (balancedPrice n d L T) (2*(coefficient d*T)) (coefficient d*H) A := by
  let J := paidItems p w h
  have b := (all_paid g 1 p R w m₀).shrink (Q:=J) (subset_univ _)
  have lim (i : Fin n) : ∑ k ∈ J, Rod.toll (stock g 1 p R w) i k ≤ 2*(coefficient d*T) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ J) fun k _ _ =>
      Rod.toll_nn _ _ i).trans (blank_toll g p R w i c)
  have nn := coefficient_nn d
  have q := exchange_bound g p R w leak
  have u := b.external lim (by positivity) (exchange_sparse g p R w u₀) G q small a
  rw [show J = paidItems p w h from rfl,paid_discount _ _ _ _ u₀,
    ← mul_assoc,← NormedSpace.exp_add,exchange_sum,
    Rod.quadratic,map_add,map_add,map_smul,Panel.blank,exchange_vanish _ _ _ _ u₀,add_zero] at u
  refine u.trans (price_mono (sum_nonneg fun k hk => b.debt_nn k hk) ?_
    (by positivity) ((norm_nonneg _).trans a) ((norm_nonneg _).trans q))
  rw [paidItems,sum_filter]
  exact balanced_cost _ _ _ _ l z c

#print axioms exchangeSecond
#print axioms price_mono
#print axioms cleared
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
