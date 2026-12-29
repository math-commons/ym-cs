import CoverReserve
import PositiveIntegral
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

/-- A common history of positive densities with single-step
comparison data. R can include gauge changes and patch conditions.
The base has m sites and the cover has d times as many. -/
inductive FoldHistory (l : ℕ+) (d C μ : ℝ) :
    ℝ → {M N : Shape} → (Field M → ℝ) → (Field N → ℝ) →
      (Field M → Field N → Prop) → Prop where
  | start {L : ℝ} {M N : Shape} {F : Field M → ℝ} {G : Field N → ℝ}
      {R : Field M → Field N → Prop}
      (first : ∀ U V, R U V →
        |log (F U)-log (G V)/d| ≤ C*count M*exp (-μ*L)) :
      FoldHistory l d C μ L F G R
  | step {L : ℝ} {M N : Shape} {F : Field M → ℝ} {G : Field N → ℝ}
      {F' : Field (fine l M) → ℝ} {G' : Field (fine l N) → ℝ}
      {R : Field M → Field N → Prop} {R' : Field (fine l M) → Field (fine l N) → Prop}
      (old : FoldHistory l d C μ (l.val*L) F' G' R')
      (next : ∀ U V, R U V →
        Nonempty (PositiveStep F' G' R' d (F U) (G V) (C*count M*exp (-μ*L)))) :
      FoldHistory l d C μ L F G R

variable {L μ : ℝ} {G : Field N → ℝ} {rel : Field M → Field N → Prop}

/-- (9P) with an explicit rate and a fourth-moment reserve. -/
theorem FoldHistory.full (g : FoldHistory l d C μ L F G rel)
    (hl : 2 ≤ l.val) (h : 0 ≤ C) (j : 0 < μ) (a : 0 < L) :
    ∀ U V, rel U V →
      |log (F U)-log (G V)/d| ≤ 2*coverBill M C μ L 4 := by
  induction g with
  | @start L M N F G R first =>
    intro U V r
    exact ((first U V r).trans (bill_initial h j a)).trans (le_mul_of_one_le_left
      (bill_sign h j a) (by norm_num))
  | @step L M N F G F' G' R R' old next ih =>
    intro U V r
    have w : 2*(1:ℝ)*(l.val:ℝ)^3 ≤ (l.val:ℝ)^4 := by
      rw [show (l.val:ℝ)^4 = (l.val:ℝ)*(l.val:ℝ)^3 by ring,mul_one]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
    have q := bill_step (M := M) h j a zero_le_one w
    rw [one_mul] at q
    obtain ⟨e⟩ := next U V r
    exact (e.step (ih (by positivity))).trans (by
      rw [two_mul (coverBill M C μ L 4)]
      exact add_le_add q (bill_initial h j a))

/-- Cost per site before taking a common cover. -/
theorem FoldHistory.site (g : FoldHistory l d C μ L F G rel)
    (hl : 2 ≤ l.val) (h : 0 ≤ C) (j : 0 < μ) (a : 0 < L)
    (center : rel 1 1) :
    |log (F 1) - log (G 1) / d| * L^4 ≤ 2*coverReserve C μ 4 * count M := by
  have m := count_pos M
  have y := g.full hl h j a _ _ center
  rw [coverBill,← mul_div_assoc,le_div_iff₀ (by positivity)] at y
  refine y.trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_of_le_one_right (by unfold coverReserve; positivity)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) a.le))

theorem FoldHistory.center (g : FoldHistory l 2 C μ L F G rel)
    (hl : 2 ≤ l.val) (h : 0 ≤ C) (j : 0 < μ) (a : 1 ≤ L) (lim : count M ≤ H)
    (center : rel 1 1) :
    2*log (F 1)-log (G 1) ≤ 4*coverReserve C μ 4 * H := by
  have y := g.site hl h j (zero_lt_one.trans_le a) center
  have x := le_mul_of_one_le_right (abs_nonneg (log (F 1) - log (G 1)/2))
    (one_le_pow₀ (n := 4) a)
  have m := mul_le_mul_of_nonneg_left lim (by unfold coverReserve; positivity :
    0 ≤ coverReserve C μ 4)
  linarith only [((le_abs_self _).trans x).trans y,m]

end
end YMCS.Torus.Vacuum.Forest
