import SectorIntegral
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

variable {N : Shape} {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
variable {p : Budget} {K J H L v : ℝ} {U : Field M}
variable {ζ : ℂ}

def Local.rate (e : Local Y B v L H) (S : ℝ) := e.t*B*S - treePrice M B e.C e.d e.D

/-- The exterior is tested on the surviving laws alone. -/
theorem Local.exit (e : Local Y B v L H) (i : Grid p W X Y B)
    (s : 0 ≤ e.rate S) :
    (far M S).variation Y ≤ W.scale Y * exp (L*v*B + H/B - e.rate S/2) := by
  have k := (i.physical.run.pairs i.good).1
  have f := e.centered.tilt k e.pos e.strength (far M S)
  have a := e.laws.tail e.prices i.physical i.regular i.good i.positive e.strength.le
    (far_away M S)
  have t := e.laws.moment e.prices i.physical i.regular i.good i.positive
  have d := Calibration.bound (f.event i.positive k t a e.power e.small e.price le_rfl) s
  rw [mul_comm]
  exact (div_le_iff₀ (Laws.scale_pos i.positive _)).mp d

structure Alignment (p : Budget) (e : Local Y B p.v p.L p.K) (ζ : ℂ) (S : ℝ) : Prop where
  sector : Sector ζ Y S
  width : 48*count M ≤ B*S
  loss : exp (-(p.d*B)) ≤ 1/2
  rate : 0 ≤ e.rate S
  residual : exp (p.cap B) + 3/2 * exp (p.L*p.v*B + p.K/B - e.rate S/2) ≤
    exp (-(e.penalty S))/8

theorem Alignment.lower {e : Local Y B p.v p.L p.K}
    (a : Alignment p e ζ S) (i : Grid p W X Y B) :
    W.scale Y * exp (-(e.penalty S)) / 8 ≤ ‖W.trace‖ := by
  have j := e.relative i a.sector a.width a.loss
  have w := e.exit i a.rate
  have m := mul_le_mul_of_nonneg_left a.residual (Laws.scale_pos i.positive Y).le
  have x : X.trace = W.trace := i.physical.run.totals.1
  have q := norm_sub_norm_le Y.trace X.trace
  rw [norm_sub_rev] at q
  rw [← x]
  linarith only [j,w,m,q,a.sector.integral,Laws.diff_trace X Y,i.discrepancy]

end
end YMCS.Torus.Vacuum.Forest
