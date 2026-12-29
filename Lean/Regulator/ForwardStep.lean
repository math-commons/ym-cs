import ForwardOnly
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
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ : ℝ}

variable {a : Cut l M} {f : Test (fine l M)} {g : Test M}
variable {I J : Laws (fine l M)} {A S T R : ℝ}

variable {L H y : ℝ} {Q : Window l M}

theorem Forward.advance (h : Forward a r ρ) (p : 0 ≤ s) (hr : 0 ≤ r)
    (v : Run W I J) (g : W.good) (w : W.positive) (b : Faces W I r A)
    (e : Saved W J T)
    (d : 3*count (fine l M)*exp (-A) + noiseCost M s ρ ≤ exp (-R))
    (m : exp (-T) + exp (-R) ≤ exp (-L)) : Saved W (J.out a p) L := by
  have j := Test.dominate _ w (v.pairs g).2 (h.rare p hr v g w b d)
  rw [Test.rare,a.omit_pure,a.omit_pair] at j
  constructor
  · rw [show W.zE - (J.out a p).zE = (W.zE - J.zE) + (J.zE - (J.out a p).zE) by abel,
      add_div]
    exact (add_le_add e.1 j.1).trans m
  · rw [show W.zP - (J.out a p).zP = (W.zP - J.zP) + (J.zP - (J.out a p).zP) by abel,
      add_div]
    exact (add_le_add e.2 j.2).trans m

/-- Bounded count induction with a margin L for lost histories and S for
the output faces. The earlier face input b is on the original forward process. -/
theorem bounded_step (h : Forward Q.cut r ρ) (p : 0 ≤ s) (hr : 0 ≤ r)
    (v : Physical W I J) (reg : W.Regular) (g : W.good) (w : W.positive)
    (b : Faces W I r A) (e : Saved W J T)
    (d₀ : 3*count (fine l M)*exp (-A) + noiseCost M s ρ ≤ exp (-R))
    (m : exp (-T) + exp (-R) ≤ exp (-L))
    (j : Tubes (J.out Q.cut p) B y C c d t) (z : Prices c D) (q : 0 ≤ t)
    (k : exp (-L) + exp (treePrice M B C d D - t*B*r) ≤ exp (-S)) :
    Saved W (J.out Q.cut p) L ∧ Faces W (I.out (Cut.whole l M) p) r S := by
  have u := h.advance p hr v.run g w b e d₀ m
  exact ⟨u,fun i => j.uncut z (.step v Q p) reg g w q (bad_away r i) u k⟩

end
end YMCS.Torus.Vacuum.Forest
