import UncutBudget
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

/-- The induction carries a bound for the discarded fraction on *all*
tori. Only the two comparison tori use it to bound the original trace. -/
def Tall (m : ℕ) (M : Shape) := ∀ i, m ≤ (M i).val

lemma tall_prev {m : ℕ} (hl : 2 ≤ l.val) (h : Tall m M) :
    Tall (2*m) (fine l M) :=
  fun i => Nat.mul_le_mul hl (h i)

structure Reference (l : ℕ+) (τ r ρ : ℝ) (k : ℤ) (n : ℕ) (B C c t : ℝ) (m : ℕ) where
  initial : Shape
  last : Shape
  W : Laws initial
  X : Laws last
  Y : Laws last
  history : ForwardHistory l τ r ρ k n B W X Y
  size : Tall m last
  links : BallPair Y B C c t

namespace Reference
variable {m : ℕ} (a : Reference l τ r ρ k n B C c t m)
include a

theorem strong (s : Saved a.W a.Y (lost a.last γ B))
    (p : Prices c D) (q : 0 ≤ t) (j : 0 ≤ C) (b : RoundBudget H C D K t r γ B)
    (h : count a.last ≤ H) :
    Faces a.W a.X r (16*γ*B) := by
  obtain ⟨g,w,_⟩ := a.history.original
  have v := a.history.process
  have y := (v.pairs g).1
  have tm := a.links.moments p b.scale v g w
  have o : exp (-lost a.last γ B) +
      exp (-(t*B*r - treePrice a.last B C 0 D)) ≤ exp (-(16*γ*B)) := by
    rw [exp_lost,neg_sub,treePrice]
    refine le_trans ?_ b.tail
    have k : 0 ≤ slope C 0 D := by
      have _ := p.price
      unfold slope
      positivity
    exact add_le_add (mul_le_mul_of_nonneg_right h (exp_pos _).le)
      (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h k]))
  intro e
  exact uncut v g w s (tm.away w y (mul_nonneg q (zero_le_one.trans b.scale))
    (bad_away r e)) o

theorem pressures (s : Saved a.W a.Y (lost a.last γ B))
    (p : Prices c D) (q : 0 ≤ t) (b : RoundBudget H C D K t r γ B)
    (h : count a.last ≤ H) :
    CenterRange a.last B C D a.W.zE (a.Y.e 1) ∧
    CenterRange a.last B C D a.W.zP (a.Y.p 1) := by
  obtain ⟨g,w,_⟩ := a.history.original
  apply a.links.calibrate p b.scale q a.history.process g w s
  rw [exp_lost]
  exact (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans b.survival

end Reference

/-- The precise single-face consequence needed of a strip comparison.
The count uses the *original* half and full traces. -/
def Spread (h x p q : ℝ) := p^8 ≤ exp (11*(2*log h-log x))*q

theorem Spread.rare {h x p q : ℝ} (u : Spread h x p q)
    (h₀ : 2*log h-log x ≤ heatPrice H C D K B)
    (b : RoundBudget H C D K t r γ B) (v : q ≤ exp (-(16*γ*B))) :
    p ≤ exp (-(γ*B)) := by
  apply le_of_pow_le_pow_left₀ (by norm_num : (8:ℕ) ≠ 0) (exp_pos _).le
  refine u.trans ((mul_le_mul_of_nonneg_left v (exp_pos _).le).trans ?_)
  rw [← exp_add,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith only [h₀,b.returnCost]

end
end YMCS.Torus.Vacuum.Forest
