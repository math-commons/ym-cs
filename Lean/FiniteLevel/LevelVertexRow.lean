import LevelVertexRatio
/-!
# The support charge from the absolute series controls the complex input
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Vertex
open YMCS.Torus YMCS.Torus.Vacuum Slice
open Cells Schur.Estimate YMCS.LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series YMCS.Degrees YMCS.RootCount
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
variable {l : ℕ+} {M : Shape} {m H : ℝ} {t δ C : ℝ}
    {s : Scale l m H} {G : RootIndex l M → HighSeries l M} {q : ℕ}
lemma price_nn (s : Scale l m H) (ht : 0 < t) (hd : 0 < δ) (q : ℕ) :
    0 ≤ price s t δ q := by
  have := highRadius_pos s
  unfold price
  positivity

theorem local_cost (ht : 0 < t) (hd : 0 < δ) (cut : 5*δ ≤ highRadius s)
    (fixed : Fixed G q) (a : Label l M) :
    Weak.bill (supportAt a.val.2) ‖c s t δ G a‖ ≤
      price s t δ q * (Real.exp (rateOut s * width a.val.2) * chargeAt s G a) := by
  have b := cost ht hd cut fixed a
  have n := price_nn s ht hd q
  have p : 1 ≤ Real.exp (rateOut s * width a.val.2) :=
    Real.one_le_exp (mul_nonneg (rate_pos s).le Metric.diam_nonneg)
  have w : 0 ≤ chargeAt s G a := by
    have := highRadius_pos s
    unfold chargeAt
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left w p) n)
  rw [Weak.bill,← mul_assoc]
  refine (mul_le_mul (weight _) b (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
  rw [chargeAt]
  ring

theorem pays (ht : 0 < t) (hd : 0 < δ) (cut : 5*δ ≤ highRadius s)
    (fixed : Fixed G q) (a : Anchored s C G) :
    Group.Paid (words l M) (c s t δ G) (price s t δ q * supportPrice s C) := by
  intro F i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (support_row s a F i) (price_nn s ht hd q))
  rw [mul_sum,sum_filter]
  apply sum_le_sum
  intro j _
  by_cases h : i ∈ supportAt j.val.2
  · simp only [Group.due,words,if_pos h]
    exact local_cost ht hd cut fixed _
  simp [Group.due,words,h]

#print axioms pays

end Vertex

end YMCS.Level.PureGuard
