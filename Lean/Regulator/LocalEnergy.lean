import TreeMoment
import TorusMass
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

variable {K J L H v d' : ℝ}

def theta (K t B : ℝ) := K/(t*B^2)

structure Local (Y : Laws M) (B v L H : ℝ) where
  r : ℝ
  C : ℝ
  c : ℝ
  d : ℝ
  t : ℝ
  D : ℝ
  K : ℝ
  J : ℝ
  laws : Tubes Y B r C c d t
  prices : Prices c D
  centered : Centered Y B K J
  counts : count M = v*B^3
  strength : 0 < t
  nn : 0 ≤ K
  small : theta K t B ≤ 1/2
  volume : K/t * slope C d D ≤ L
  residual : J + K/t * (9/2) ≤ H

namespace Local
variable (e : Local Y B v L H)

include e in
lemma pos : 0 < B := zero_lt_one.trans_le e.laws.scale

lemma power : 0 ≤ theta e.K e.t B :=
  div_nonneg e.nn (mul_nonneg e.strength.le (sq_nonneg _))

theorem price : e.J/B + theta e.K e.t B * treePrice M B e.C e.d e.D ≤ L*v*B + H/B := by
  have p := e.pos
  have q := e.strength
  have n := e.nn
  have t : 0 ≤ v := by
    have z := count_pos M
    rw [e.counts] at z
    exact (pos_of_mul_pos_left z (pow_pos p _).le).le
  have a := mul_le_mul_of_nonneg_right e.volume (mul_nonneg t p.le)
  have b := div_le_div_of_nonneg_right e.residual p.le
  have h := mul_le_mul_of_nonneg_left (log_le_self p.le) (show 0 ≤ e.K/e.t*(9/2)/B^2 by positivity)
  rw [treePrice,e.counts,theta]
  calc
    _ = e.K/e.t * slope e.C e.d e.D * (v*B) + e.J/B + e.K/e.t*(9/2)/B^2 * log B := by
      field_simp
      ring
    _ ≤ (L*(v*B)) + e.J/B + e.K/e.t*(9/2)/B^2 * B :=
      add_le_add (add_le_add_left a _) h
    _ ≤ _ := by
      rw [show e.K/e.t*(9/2)/B^2 * B = e.K/e.t*(9/2)/B by field_simp]
      rw [add_div] at b
      linarith only [b]

def checks (g : W.good) (w : W.positive) (a : W.Regular) (u : Physical W X Y)
    (f : Test M) (r : f.rare W X d') : Checks W X Y f (L*v*B + H/B) d' where
  y := energyWeight e.t B
  A := e.J/B
  θ := theta e.K e.t B
  T := treePrice M B e.C e.d e.D
  shape := e.centered.tilt (u.run.pairs g).1 e.pos e.strength f
  moment := e.laws.moment e.prices u a g w
  prob := r
  lo := e.power
  hi := e.small
  price := e.price

end Local

end
end YMCS.Torus.Vacuum.Forest
