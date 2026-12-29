import LocalEnergy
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

namespace Local
variable {I S : Shape} {X₀ Y₀ : Laws I} {X₁ Y₁ : Laws S}
    {N₀ : Shape} {p : Budget} {F β w b q : ℝ} {k : ℤ}

theorem target (f : Test M)
    (e : Local Y F (w*p.v) p.L (p.L*q))
    (h : CompareAt p N₀ N β k X₀ Y₀ X₁ Y₁ X Y F B w b c) :
    0 < ‖Z N β k‖ ∧ f.variation Y / ‖Z N β k‖ ≤ exp (CompareAt.price p F B w b c q) ∧
    f.variation Y / ‖Z N β k‖ ≤ exp (CompareAt.price p F B w b c q) *
      (f.product (Laws.start N β k) X)^((1-theta e.K e.t F)/2) := by
  have a := e.laws.moment e.prices h.target (Laws.start_regular _ _ _)
    (Laws.initial _ _ _) (Laws.actual_positive _ _ _)
  have j := e.centered.tilt (h.target.run.pairs (Laws.initial _ _ _)).1 e.pos e.strength f
  have y : theta e.K e.t F ≤ 1 := e.small.trans (by norm_num)
  have x : e.J/F + theta e.K e.t F * treePrice M F e.C e.d e.D ≤
      p.L*(w*p.v*F + q/F) := by
    exact e.price.trans_eq (by ring)
  have t := h.event j a e.power y x
  exact ⟨t.1,(h.absolute j a e.power y x).2,t.2⟩

/-- At a failure, the positive probabilities and the same real
energy comparisons suffice to construct the test on this grid. -/
def failure (z : Grid p W X Y B) (e : Local Y B p.v p.L p.K)
    (k : 0 ≤ p.K) {f : Test M} (r : f.rare W X (p.d*B)) :
    Checks W X Y f (p.K+p.L*p.v*B) (p.d*B) := by
  let a := e.checks z.good z.positive z.regular z.physical f r
  refine { a with price := a.price.trans ?_ }
  rw [add_comm p.K]
  exact add_le_add_right (div_le_self k e.laws.scale) _

end Local

end
end YMCS.Torus.Vacuum.Forest
