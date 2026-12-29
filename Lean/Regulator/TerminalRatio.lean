import TorusAbsolute
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison Real
noncomputable section
variable {M N : Shape} {W : Laws N} {X Y : Laws M} {p : Budget}
    {S A a B F : ℝ} {ζ : ℂ} {e : Local Y B p.v p.L p.K}

/-- On an aligned box the price for returning to the uncut trace
is relative to the signed modulus already integrated at this grid. -/
theorem Alignment.quarter (h : Alignment p e ζ S) (i : Grid p W X Y B) :
    Y.mass/4 ≤ ‖W.trace‖ ∧ ‖W.trace‖ ≤ 2*Y.mass := by
  have j := e.relative i h.sector h.width h.loss
  have w := e.exit i h.rate
  have m := mul_le_mul_of_nonneg_left h.residual (Laws.scale_pos i.positive Y).le
  have x : X.trace = W.trace := i.physical.run.totals.1
  have q := norm_sub_norm_le Y.trace X.trace
  rw [norm_sub_rev] at q
  rw [← x]
  have z := mul_nonneg (Laws.scale_pos i.positive Y).le
    (exp_pos (p.L*p.v*B+p.K/B-e.rate S/2)).le
  constructor
  · linarith only [j,w,m,q,h.sector.integral,Laws.diff_trace X Y,i.discrepancy]
  · linarith only [j,m,z,norm_nonneg Y.trace,norm_sub_norm_le X.trace Y.trace,Y.le_mass,
      Laws.diff_trace X Y,i.discrepancy]

theorem Local.unrestricted (i : Grid p W X Y B) (e : Local Y B p.v p.L p.K) :
    Y.mass ≤ W.scale Y * exp (p.L*p.v*B + p.K/B) := by
  have f := e.centered.tilt (i.physical.run.pairs i.good).1 e.pos e.strength (Test.sure M)
  have t := e.laws.moment e.prices i.physical i.regular i.good i.positive
  have u := (f.absolute i.positive i.physical.run i.good t e.power e.small).trans
    (exp_le_exp.mpr e.price)
  rw [mul_comm,← div_le_iff₀ (Laws.scale_pos i.positive _)]
  simpa only [Test.variation,Test.sure,mul_one,Laws.mass] using u

def lowCost (e : Local Y B p.v p.L p.K) (S : ℝ) :=
  log 4 - floorLog M e.C e.d e.D (√B) + (e.K*S+e.J)/B

def highCost (e : Local Y B p.v p.L p.K) :=
  log 4 + roofLog M e.C e.D (√B) + (p.L*p.v*B + p.K/B)

theorem Alignment.center (h : Alignment p e ζ S) (i : Grid p W X Y B) :
    log ‖Y.a 1‖ - lowCost e S ≤ log ‖W.trace‖ ∧
    log ‖W.trace‖ ≤ log ‖Y.a 1‖ + highCost e := by
  have u := one_le_sqrt.mpr e.laws.scale
  have b := (sq_sqrt (zero_le_one.trans e.laws.scale)).symm
  have d := e.floor (i.physical.run.pairs i.good).1 (i.physical.regular i.regular)
    i.live h.width h.sector.nonzero u b
  have v := e.roof i h.loss u b
  have n := norm_pos_iff.mpr i.live.1
  have l := (div_le_div_of_nonneg_right d (show (0:ℝ) ≤ 4 by norm_num)).trans (h.quarter i).1
  have j := log_le_log (by positivity) l
  rw [log_div (by positivity) (by norm_num),log_mul n.ne' (exp_pos _).ne',log_exp] at j
  have k := (e.unrestricted i).trans (mul_le_mul_of_nonneg_right v (exp_pos _).le)
  have t := ((h.quarter i).2.trans (mul_le_mul_of_nonneg_left k
    (show (0:ℝ) ≤ 2 by norm_num)))
  rw [show ∀ x y z : ℝ, 2*(x*(y*2)*z) = 4*x*y*z by intros; ring] at t
  have m := log_le_log (h.calibrate i).1 t
  rw [log_mul (by positivity) (exp_pos _).ne',log_mul (by positivity) (exp_pos _).ne',
    log_mul (by norm_num) n.ne',log_exp,log_exp] at m
  unfold lowCost highCost
  constructor <;> linarith only [j,m]

end
end YMCS.Torus.Vacuum.Forest
