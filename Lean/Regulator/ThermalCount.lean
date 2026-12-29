import TerminalRatio
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison Real
noncomputable section
variable {M N : Shape} {W : Laws N} {X Y : Laws M} {p : Budget}
    {S A a B F : ℝ} {ζ : ℂ} {e : Local Y B p.v p.L p.K}
variable {M₁ N₁ N' : Shape} {W₁ : Laws N₁} {X₁ Y₁ : Laws M₁} {W' : Laws N'}
    {p₁ : Budget} {e₁ : Local Y₁ B p₁.v p₁.L p₁.K} {ζ₁ : ℂ} {S₁ w b c : ℝ}

/-- Constants for a full cube and its half, with possibly different
tree prices, terminal neighborhoods and induction budgets. -/
def countPrice (e : Local Y B p.v p.L p.K) (e₁ : Local Y₁ B p₁.v p₁.L p₁.K)
    (S b : ℝ) :=
  b + 3*log 4 + 2*e₁.C*count M₁ + (e.C+48*e.d)*count M +
    4*(count M₁-1)*e₁.D + (2*count M+1)*e.D +
    2*(p₁.L*p₁.v*B + p₁.K/B) + (e.K*S+e.J)/B

theorem count_cost (e : Local Y B p.v p.L p.K) (e₁ : Local Y₁ B p₁.v p₁.L p₁.K)
    (S b : ℝ) (v : count M = 2*count M₁) :
    b + 2*highCost e₁ + lowCost e S = countPrice e e₁ S b + 15/2*log B := by
  have j := e.pos
  have l : log (√B) = log B/2 := by
    have a := log_pow (√B) 2
    rw [sq_sqrt j.le] at a
    norm_num at a
    linarith
  have a : (Fintype.card (Node M₁):ℝ) = count M₁ - 1 := by linarith only [count_node M₁]
  unfold lowCost highCost floorLog roofLog countPrice
  rw [a,l,v]
  ring

theorem count_bound (j : Grid p W X Y B) (z : Alignment p e ζ S)
    (j₁ : Grid p₁ W₁ X₁ Y₁ B) (z₁ : Alignment p₁ e₁ ζ₁ S₁)
    (v : count M = 2*count M₁)
    (u : 2*log ‖Y₁.a 1‖ - log ‖Y.a 1‖ ≤ b) :
    2*log ‖W₁.trace‖ - log ‖W.trace‖ ≤ countPrice e e₁ S b + 15/2*log B := by
  rw [← count_cost e e₁ S b v]
  linarith only [(z.center j).1,(z₁.center j₁).2,u]

end
end YMCS.Torus.Vacuum.Forest
