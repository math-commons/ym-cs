import JetStepOdd
import JetBandScales
/-!
# Large and small relative mesh sizes in the odd part

Use the scale ratio x = d / a_out. The full odd contribution from
outside the interval [a,1/a] costs O(a z), with no dependence on
either endpoint of the history.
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

open YMCS.Curvature.Scales
variable {a : ℝ}

def outer (p : Controls) (R : ℝ) :=
  (1+R*p.δ^2) * (majorant p.c p.B * powerPrice p.δ 4 * outsidePrice p.c 0 +
    p.K^2 * powerPrice p.δ 6 * outsidePrice p.c 3)

def window (a : ℝ) := YMCS.Curvature.Scales.band (h.n+1) h.x a

theorem small_large (hz : 0 < z) (ha : 0 ≤ a) (hR : 0 ≤ R)
    (q : h.Projections v R) :
    (∑ i ∈ (h.window a)ᶜ, |(h.increment i).im|) ≤ outer p R * a * z := by
  let B := majorant p.c p.B * powerPrice p.δ 4 * z^1
  let D := p.K^2 * powerPrice p.δ 6 * z^1
  have nB : 0 ≤ B := mul_nonneg (mul_nonneg (price_nn p.hc p.hb) (powerPrice_pos p.hd _).le)
    (pow_nonneg hz.le _)
  have nD : 0 ≤ D := mul_nonneg (mul_nonneg (sq_nonneg _) (powerPrice_pos p.hd _).le)
    (pow_nonneg hz.le _)
  have small := mul_le_mul_of_nonneg_left (outside h.physical.steps p.hc ha 0) nB
  have big := mul_le_mul_of_nonneg_left (outside h.physical.steps p.hc ha 3) nD
  rw [mul_sum] at small big
  have k : 0 ≤ 1+R*p.δ^2 := by positivity
  have t := mul_le_mul_of_nonneg_left (add_le_add small big) k
  rw [← sum_add_distrib,mul_sum] at t
  refine le_trans (sum_le_sum fun i _ => (h.odd_cost v hR i (q i)).trans ?_) (t.trans_eq ?_)
  · exact mul_le_mul_of_nonneg_left (add_le_add (h.passed_at 1 (by decide) i)
      (h.direct_at 1 (by decide) i)) k
  unfold B D outer
  ring

theorem window_size (ha : 0 < a) (N : ℕ) (cut : 1 < 2^N * a^2) :
    (h.window a).card ≤ N := band_card h.physical.steps ha N cut

#print axioms small_large
#print axioms window_size
end YMCS.Marked.XJ.Match.Compatible.Cluster.History
end
