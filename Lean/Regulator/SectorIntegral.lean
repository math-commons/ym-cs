import FlatSector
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

theorem Sector.integral (e : Sector ζ Y S) :
    Y.mass/2 - 3/2 * (far M S).variation Y ≤ ‖Y.trace‖ := by
  have i := Y.ia.norm.div_const 2
  have k := ((far M S).weight Y.ia.norm).const_mul ((3:ℝ)/2)
  have w := Y.ia.const_mul ζ
  have a := integral_mono (i.sub k) w.re e.point
  rw [integral_sub' i k,integral_div,integral_const_mul,integral_re w,integral_const_mul] at a
  refine a.trans ((Complex.re_le_norm _).trans_eq ?_)
  rw [norm_mul,e.unit,one_mul]
  rfl

def Local.penalty (e : Local Y B v L H) (S : ℝ) :=
  treePrice M B e.C e.d e.D + (e.K*S+e.J)/B

theorem Local.relative (e : Local Y B v L H) (i : Grid p W X Y B)
    (s : Sector ζ Y S) (n : 48*count M ≤ B*S)
    (d : exp (-(p.d*B)) ≤ 1/2) :
    W.scale Y * exp (-(e.penalty S)) / 2 ≤ Y.mass := by
  have b := (sq_sqrt (zero_le_one.trans e.laws.scale)).symm
  have h := one_le_sqrt.mpr e.laws.scale
  have a := e.floor (i.physical.run.pairs i.good).1 (i.physical.regular i.regular)
    i.live n s.nonzero h b
  have q := e.roof i d h b
  refine le_trans ?_ a
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right q (exp_pos _).le)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [show ∀ x y z : ℝ, x*(y*2)*z/2 = x*(y*z) by intros; ring,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [exp_le_exp,penalty]
  linarith only [unmatched (C := e.C) (d := e.d) M e.prices.price b]

end
end YMCS.Torus.Vacuum.Forest
