import ThermalPressure
import PairedRead
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison Real
noncomputable section
variable {M N : Shape} {W : Laws N} {X Y : Laws M} {p : Budget}
    {S A a B F : ℝ} {ζ : ℂ} {e : Local Y B p.v p.L p.K}
variable {M₁ N₁ N' : Shape} {W₁ : Laws N₁} {X₁ Y₁ : Laws M₁} {W' : Laws N'}
    {p₁ : Budget} {e₁ : Local Y₁ B p₁.v p₁.L p₁.K} {ζ₁ : ℂ} {S₁ w b c : ℝ}

lemma unit_count (M : Shape) : 1 ≤ count M := by
  rw [← count_node]
  exact le_add_of_nonneg_left (by positivity)

theorem uniform_count (x : Constants e S A a) (y : Constants e₁ S₁ A a)
    (j : 0 ≤ e.C) (u : b ≤ A) :
    countPrice e e₁ S b ≤ 5*A + 3*log 4 := by
  have h := x.energy
  have k := y.energy
  unfold slope at h k
  have nn (N : Shape) : 0 ≤ count N := zero_le_one.trans (unit_count N)
  have d := e.prices.price
  have t := (div_le_div_of_nonneg_right (le_abs_self (e.K*S+e.J)) e.pos.le).trans
    (div_le_self (abs_nonneg _) e.laws.scale)
  unfold countPrice
  linarith only [u,h,k,t,abs_nonneg (e₁.K*S₁+e₁.J),y.cost.2,
    mul_nonneg j (nn M),mul_nonneg e₁.laws.upper (nn M₁),e₁.prices.price,
    mul_le_mul_of_nonneg_right (unit_count M) d,d]

def absolutePrice (p : Budget) (F B w q A : ℝ) :=
  w*(38*A + log 8 + 21*log 4 + 57*log B) +
    p.L*q/F + (p.C/p.a+p.L)*(w*p.v)*F

theorem uniform_price (x : Constants e S A a) (y : Constants e₁ S₁ A a)
    (j : 0 ≤ e.C) (u : b ≤ A) (v : c ≤ A) (g : 0 ≤ w) (F q : ℝ) :
    reportPrice p F B w c (countPrice e e₁ S b + 15/2*log B) q (e.penalty S) ≤
      absolutePrice p F B w q A := by
  unfold reportPrice absolutePrice
  refine add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left ?_ g) _) _
  have r := div_le_self (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.residual) e.laws.scale
  linarith only [x.prices.1,uniform_count x y j u,v,r,x.stop,x.positive]

end
end YMCS.Torus.Vacuum.Forest
