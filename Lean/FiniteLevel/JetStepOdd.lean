import JetLeadingOdd
import JetOddSum
/-!
# An order gain for the full odd increment, step by step
-/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical
namespace YMCS.Marked.XJ.Match.Compatible.Cluster.History
open PairStep PairStep.Inherited PairStep.Inherited.Transport
variable {k : ℤ} {p : Controls} {z : ℝ} {start : Sample} (h : History k p z start)


open YMCS.Curvature.Jet
variable (v : h.Charts)
variable {R : ℝ} (b : h.Projections v R)


theorem base_cost (hR : 0 ≤ R) (i : Fin (h.n+1)) (q : Resolution.Projection (v i) R) :
    |(v i).gaussianTerm.im| ≤
      R*p.δ^2 * (h.passedPrice 1 i + h.directPrice 1 i) := by
  let s := h.T i
  let a := h.A i
  let w := v i
  have z := Leading.mean_leading w.mixed (Resolution.jointFactors a) w.spare
    _ q.carry q.carry_jets q.carried
  have y := Leading.pair_leading w.probes (Resolution.factors s) w.spare
    _ q.pair q.pair_jets q.separated
  rw [w.temp,w.width] at z y
  have m := z.trans (two_more s.pos p.hd (h.physical.width i) hR 2)
  rw [mul_right_comm] at y
  have d := y.trans (mul_le_mul_of_nonneg_right
    (two_more s.pos p.hd (h.physical.width i) hR 4) (exp_pos _).le)
  change |w.gaussianTerm.im| ≤ _
  rw [Resolution.gaussianTerm,Complex.add_im]
  refine (abs_add_le _ _).trans ?_
  rw [Resolution.carryBase,Resolution.directBase,Complex.mul_im,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_im,zero_mul,zero_mul,add_zero,add_zero,
    Complex.ofReal_re,Complex.ofReal_re,abs_mul,abs_mul,abs_of_pos (a.wp 0),abs_of_pos s.wp']
  refine (add_le_add (mul_le_mul_of_nonneg_left m (a.wp 0).le)
    (mul_le_mul_of_nonneg_left d s.wp'.le)).trans_eq ?_
  change a.w 0 * (R*p.δ^2 * loadFactor s.ε p.δ 4) +
    s.weight * (R*p.δ^2 * loadFactor s.ε p.δ 6 * exp (-s.separation)) =
      R*p.δ^2 * (a.w 0 * loadFactor s.ε p.δ 4 +
        s.weight * exp (-s.separation) * loadFactor s.ε p.δ 6)
  ring

lemma one_step (i : Fin (h.n+1)) :
    ‖h.increment i - (v i).gaussianTerm‖ ≤ h.passedPrice 1 i + h.directPrice 1 i := by
  let s := h.T i
  let a := h.A i
  have f := width_cost s.pos p.hd (h.physical.width i)
  have u := ((v i).mean_price 4).trans (mul_le_mul_of_nonneg_left (f 4) (a.wp 0).le)
  have z := ((v i).pair_price 6).trans (mul_le_mul_of_nonneg_left (f 6)
    (mul_pos s.wp' (exp_pos _)).le)
  rw [increment,← (v i).identify_prefixes.2.1,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add u z)

theorem odd_cost (hR : 0 ≤ R) (i : Fin (h.n+1)) (q : Resolution.Projection (v i) R) :
    |(h.increment i).im| ≤
      (1+R*p.δ^2) * (h.passedPrice 1 i + h.directPrice 1 i) := by
  have d := (Complex.abs_im_le_norm _).trans (h.one_step v i)
  rw [Complex.sub_im] at d
  rw [add_mul,one_mul]
  exact le_trans (le_of_eq (congrArg abs (sub_add_cancel _ _).symm))
    ((abs_add_le _ _).trans (add_le_add d (h.base_cost v hR i q)))

#print axioms odd_cost
end YMCS.Marked.XJ.Match.Compatible.Cluster.History
end
