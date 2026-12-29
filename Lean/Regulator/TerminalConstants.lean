import LogThreshold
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

lemma half_lost (b : p.large B) : exp (-(p.d*B)) ≤ 1/2 := by
  have u : p.η ≤ p.d := by
    have z := mul_nonneg (add_nonneg (div_nonneg p.cost p.ap.le) p.tilt) p.vol
    linarith only [z,p.margin,p.tail]
  rw [exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    ((log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mp
      (b.2.trans (mul_le_mul_of_nonneg_right u b.1.le)))

variable {a : ℝ} {e : Local Y B p.v p.L p.K}

structure Constants (e : Local Y B p.v p.L p.K) (S A a : ℝ) : Prop where
  positive : 0 ≤ p.K
  stop : p.K + 2*p.R ≤ A
  mass : p.L*count M + p.K ≤ A
  energy : slope e.C e.d e.D * count M + |e.K*S+e.J| ≤ A
  shrink : a ≤ p.η
  decay : a ≤ e.t*S

theorem Constants.cost (k : Constants e S A a) :
    p.cap B ≤ A-a*B ∧ p.L*p.v*B + p.K/B ≤ A := by
  have h := e.laws.scale
  have x := e.pos
  have v := div_le_self (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.residual) h
  have j := mul_nonneg (mul_nonneg (div_nonneg p.cost p.ap.le) p.vol) x.le
  have w := mul_le_mul_of_nonneg_right k.shrink x.le
  constructor
  · rw [Budget.cap,Budget.fee]
    linarith only [k.stop,v,j,w]
  have r := k.mass
  rw [e.counts] at r
  have z : B ≤ B^3 := by simpa only [pow_one] using pow_le_pow_right₀ h (by decide : 1 ≤ 3)
  linarith only [r,div_le_self k.positive h,
    mul_le_mul_of_nonneg_left z (mul_nonneg p.tilt p.vol)]

theorem Constants.prices (k : Constants e S A a) :
    e.penalty S ≤ A+9/2*log B ∧ a*B-(A+9/2*log B) ≤ e.rate S := by
  have j := div_le_div_of_nonneg_right (le_abs_self (e.K*S+e.J)) e.pos.le
  have v := div_le_self (abs_nonneg (e.K*S+e.J)) e.laws.scale
  rw [Local.penalty,Local.rate,treePrice]
  exact ⟨by linarith only [k.energy,j,v],
    by linarith only [k.energy,abs_nonneg (e.K*S+e.J),
      mul_le_mul_of_nonneg_right k.decay e.pos.le]⟩

end
end YMCS.Torus.Vacuum.Forest
