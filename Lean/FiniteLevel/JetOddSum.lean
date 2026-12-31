import JetExpansion
import JetOddLayer
import JetOddPower
/-!
# Summing the nonlinear errors in the odd sector

The leading part consists of three types of terms. They are the
variation of a marked quadratic, a covariance with the phase and
the third cumulant of the two marks with that phase.
-/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace YMCS.Marked.XJ.Match.Compatible.Cluster.History
open PairStep PairStep.Inherited PairStep.Inherited.Transport
variable {k : ℤ} {p : Controls} {z : ℝ} {start : Sample} (h : History k p z start)


open YMCS.Curvature.Jet
variable (v : h.Charts)
abbrev Projections (R : ℝ) := ∀ i, Resolution.Projection (v i) R
variable {R : ℝ} (b : h.Projections v R)

def linear := ∑ i, (b i).scalar

def oddPrice (p : Controls) (R : ℝ) := (1 + expense p.δ R) * p.high

lemma scalar_cost (hR : 0 ≤ R) (i : Fin (h.n+1)) :
    |((v i).gaussianTerm + (v i).interactionTerm).im - (b i).scalar| ≤
    expense p.δ R * (h.passedPrice 2 i + h.directPrice 2 i) := by
  have t := (h.T i).pos
  have d := h.physical.width i
  have a := two_more t p.hd d hR 4
  have e : R*p.δ^2 ≤ expense p.δ R := le_add_of_nonneg_right (sq_nonneg _)
  have m := a.trans (mul_le_mul_of_nonneg_right e (factor_nn t p.hd 6))
  have u := mul_le_mul_of_nonneg_left m ((h.A i).wp 0).le
  have f := mul_le_mul_of_nonneg_left (pair_more t p.hd d hR)
    (mul_pos (h.T i).wp' (exp_pos (-(h.T i).separation))).le
  refine (b i).bound.trans ((add_le_add u f).trans_eq ?_)
  change _ + _ * (expense p.δ R * loadFactor (h.T i).ε p.δ 8) =
    expense p.δ R * ((h.A i).w 0 * loadFactor (h.T i).ε p.δ 6 +
      (h.T i).weight * exp (-(h.T i).separation) * loadFactor (h.T i).ε p.δ 8)
  unfold expense
  ring

theorem nonlinear (hz : 0 < z) (hR : 0 ≤ R) :
    (∑ i, |((v i).gaussianTerm + (v i).interactionTerm).im - (b i).scalar|) ≤
      expense p.δ R * (p.high * z^2) := by
  refine (sum_le_sum fun i _ => h.scalar_cost v b hR i).trans ?_
  rw [← mul_sum,sum_add_distrib,Controls.high,add_mul,add_comm (PairStep.budget .. * _)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (h.passed_price hz.le 2 le_rfl) (h.direct_price hz.le 2 (by decide)))
    (expense_nn _ hR)

theorem odd_estimate (hz : 0 < z) (hR : 0 ≤ R) :
    |start.read.im - h.linear v b| ≤ oddPrice p R * z^2 + p.rough * z^3 := by
  have c := (Complex.abs_im_le_norm _).trans (h.comparison v hz).2.2
  rw [Complex.sub_im] at c
  have m := (abs_sum_le_sum_abs _ _).trans (h.nonlinear v b hz hR)
  rw [Finset.sum_sub_distrib,← Complex.im_sum,sum_add_distrib] at m
  refine (abs_sub_le _ (h.principal v + h.response v).im _).trans
    ((add_le_add c m).trans_eq ?_)
  unfold oddPrice
  ring

#print axioms nonlinear
#print axioms odd_estimate
end YMCS.Marked.XJ.Match.Compatible.Cluster.History
end
