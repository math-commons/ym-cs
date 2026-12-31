import JetChosenRows
import JetCluster
/-!
# Scale estimates for arbitrary prescribed rows
-/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace YMCS.Marked.XJ.Match.Compatible.Cluster.History
open PairStep PairStep.Inherited PairStep.Inherited.Transport
variable {k : ℤ} {p : Controls} {z : ℝ} {start : Sample} (h : History k p z start)


open YMCS.Curvature YMCS.Curvature.Scales
variable (v : ∀ i, Resolution (h.A i))

def directPrice (R : ℕ) (i : Fin (h.n+1)) :=
  (h.T i).weight * exp (-(h.T i).separation) *
  (Jet.coefficient (2*(2+R)) / p.δ * (h.T i).ε)^(2*(2+R))

def passedPrice (R : ℕ) (i : Fin (h.n+1)) :=
  (h.A i).w 0 * (Jet.coefficient (2*(1+R)) / p.δ * (h.T i).ε)^(2*(1+R))

lemma direct_at (R : ℕ) (hR : R ≤ 5) (i : Fin (h.n+1)) :
    h.directPrice R i ≤ p.K^2 * powerPrice p.δ (2*(2+R)) * z^R *
      (h.x i ^ (5-R+1) * exp (-(p.c*h.x i))) := by
  have hd := p.hd
  refine payment (h.T i).pos (h.T i).scale (h.physical.spacing i) hd le_rfl
    2 R (5-R+1) (h.T i).wp'.le ?_ (h.physical.distance i)
  rw [show 5-R+1+R = 6 by omega]
  have hh := mul_le_mul (h.physical.size i 0) (h.physical.size i 1) ((h.T i).wp 1).le
    (((h.T i).wp 0).le.trans (h.physical.size i 0))
  exact hh.trans_eq (by ring)

theorem direct_price (hz : 0 ≤ z) (R : ℕ) (hR : R ≤ 5) :
    (∑ i, h.directPrice R i) ≤
      PairStep.budget p.c p.K p.δ R * z^R := by
  have hc := p.hc
  have hd := p.hd
  let u := p.K^2 * powerPrice p.δ (2*(2+R)) * z^R
  have nn : 0 ≤ u := mul_nonneg (mul_nonneg (sq_nonneg _) (powerPrice_pos hd _).le)
    (pow_nonneg hz _)
  have absum := mul_le_mul_of_nonneg_left (fin_scales h.physical.steps hc (5-R)) nn
  rw [mul_sum] at absum
  refine le_trans (sum_le_sum fun i _ => h.direct_at R hR i) (absum.trans_eq ?_)
  unfold u PairStep.budget
  ring

lemma passed_at (R : ℕ) (hR : R ≤ 2) (i : Fin (h.n+1)) :
    h.passedPrice R i ≤ majorant p.c p.B * powerPrice p.δ (2*(1+R)) * z^R *
      (h.x i ^ (2-R+1) * exp (-(p.c*h.x i))) := by
  have hd := p.hd
  have hc := p.hc
  have hB := p.hb
  have hi := h.physical.steps.nn i i.isLt.le
  have o := output_pos (h.T i)
  have hn := price_nn hc hB
  let W := majorant p.c p.B * (h.T i).output ^ 1 * h.x i ^ 3
  have M : W ≤ majorant p.c p.B * (h.T i).output ^ 1 * h.x i ^ (2-R+1+R) := by
    rw [show 2-R+1+R = 3 by omega]
  refine le_trans ?_ (payment (h.T i).pos (h.T i).scale (h.physical.spacing i) hd le_rfl
    1 R (2-R+1) (by unfold W; positivity) M le_rfl)
  exact mul_le_mul_of_nonneg_right (sizes_bound h.inherited hc hB i hi)
    (pow_nonneg (mul_nonneg (div_nonneg (Jet.coefficient_pos _).le
      hd.le) (h.T i).pos.le) _)

theorem passed_price (hz : 0 ≤ z) (R : ℕ) (hR : R ≤ 2) :
    (∑ i, h.passedPrice R i) ≤
      Inherited.budget p.c p.B p.δ R * z^R := by
  have hc := p.hc
  have hd := p.hd
  have hB := p.hb
  let u := majorant p.c p.B * powerPrice p.δ (2*(1+R)) * z^R
  have nn : 0 ≤ u := mul_nonneg (mul_nonneg (price_nn hc hB) (powerPrice_pos hd _).le)
    (pow_nonneg hz _)
  have absum := mul_le_mul_of_nonneg_left (fin_scales h.physical.steps hc (2-R)) nn
  rw [mul_sum] at absum
  refine le_trans (sum_le_sum fun i _ => h.passed_at R hR i) (absum.trans_eq ?_)
  unfold u Inherited.budget
  ring

theorem pair_sum (hz : 0 ≤ z) (R : ℕ) (hR : R ≤ 5) :
    (∑ i, ‖(h.T i).value - (v i).pairPrefix (2*(2+R))‖) ≤
      PairStep.budget p.c p.K p.δ R * z^R := by
  refine le_trans (sum_le_sum fun i _ => ((v i).pair_price _).trans ?_) (h.direct_price hz R hR)
  unfold directPrice
  have w := (h.T i).wp'
  have t := (h.T i).pos
  have u := (h.T i).p.room.scale
  have q := Jet.coefficient_pos (2*(2+R))
  have d := p.hd
  have a := h.physical.width i
  gcongr

theorem mean_sum (hz : 0 ≤ z) (R : ℕ) (hR : R ≤ 2) :
    (∑ i, ‖(h.A i).change - (v i).meanPrefix (2*(1+R))‖) ≤
      Inherited.budget p.c p.B p.δ R * z^R := by
  refine le_trans (sum_le_sum fun i _ => ((v i).mean_price _).trans ?_) (h.passed_price hz R hR)
  unfold passedPrice
  have w := (h.A i).wp 0
  have t := (h.T i).pos
  have u := (h.T i).p.room.scale
  have q := Jet.coefficient_pos (2*(1+R))
  have d := p.hd
  have a := h.physical.width i
  gcongr

#print axioms pair_sum
#print axioms mean_sum
end YMCS.Marked.XJ.Match.Compatible.Cluster.History
end
