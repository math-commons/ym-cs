import PositiveSurvival
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

open Real YMCS.Vertices

def reserve {N : Shape} (p : Budget) (W : Laws N) (Y : Laws M) (B : ℝ) :=
  log (W.scale Y) - p.fee B

/-- Induction invariant on the actual fields, with B the current inverse coupling. -/
structure Grid {N : Shape} (p : Budget) (W : Laws N) (X Y : Laws M) (B : ℝ) : Prop where
  good : W.good
  positive : W.positive
  regular : W.Regular
  physical : Physical W X Y
  live : Y.live 1
  large : p.large B
  saved : Saved W Y (p.d*B)
  discrepancy : (X.sub Y).mass ≤ W.scale Y * exp (p.cap B)

namespace Grid
variable {N : Shape} {W : Laws N} {p : Budget} {F B : ℝ}

theorem start (M : Shape) (β : ℝ) (k : ℤ) (h : p.large β) :
    Grid p (Laws.start M β k) (Laws.start M β k) (Laws.start M β k) β := by
  have u := Laws.actual_positive M β k
  refine ⟨Laws.initial _ _ _,u,Laws.start_regular _ _ _,.start,Laws.nonzero _ _ _,h,?_,?_⟩
  · simp [Saved, (exp_pos _).le]
  have e : ((Laws.start M β k).sub (Laws.start M β k)).mass = 0 := by
    simp [Laws.mass,Laws.sub]
  rw [e]
  exact (mul_pos (Laws.scale_pos u _) (exp_pos _)).le

variable {X Y : Laws (fine l M)} {D : Window l M}

theorem carry (r : Grid p W X Y F) (hs : 0 ≤ s)
    (h : p.large B) (g : (1+p.a)*B ≤ F)
    (u : (Y.out D.cut hs).live 1)
    (d : |log (W.scale Y) - log (W.scale (Y.out D.cut hs))| ≤ p.charge B)
    (c : Checks W X Y (D.cut.fail hs) (p.K + p.L*p.v*F) (p.d*F)) :
    Grid p W (X.out (Cut.whole l M) hs) (Y.out D.cut hs) B ∧
    reserve p W Y F ≤ reserve p W (Y.out D.cut hs) B := by
  refine ⟨⟨r.good,r.positive,r.regular,.step r.physical D hs,u,h,?_,?_⟩,?_⟩
  · exact r.saved.advance (Test.dominate _ r.positive (r.physical.run.pairs r.good).2 c.prob) h g
  · exact (Laws.charge X Y D.cut hs).trans
      (p.advance (Laws.scale_pos r.positive _) (Laws.scale_pos r.positive _) h g d
        r.discrepancy (c.pay r.good r.positive r.physical.run r.large.1))
  · unfold reserve
    linarith only [(abs_le.mp d).2,p.fee_le h.1 g]

theorem step [LinearOrder (Free l M)] {τ : ℝ} {A : Field (fine l M) → ℝ}
    {H : Form (Slice.bare l M τ A 1 1)} {P : Parameters} {a : ℝ}
    (r : Grid p W X Y F) (hs : 0 ≤ heat τ P.t)
    (h : p.large B) (g : (1+p.a)*B ≤ F)
    (j : Identifies D H P.t (P.δ/P.t)) (f : FourSources Y H P (a*B))
    (ha : 0 < a) (n : (Fintype.card (Site M) : ℝ) = p.v*B^3)
    (b : 5/2 * multiplicity l ≤ p.C * a^2)
    (c : Checks W X Y (D.cut.fail hs) (p.K + p.L*p.v*F) (p.d*F)) :
    Grid p W (X.out (Cut.whole l M) hs) (Y.out D.cut hs) B ∧
    reserve p W Y F ≤ reserve p W (Y.out D.cut hs) B := by
  have z := f.measured ha j hs (r.physical.regular r.regular)
    (r.physical.run.pairs r.good).1 r.live r.positive n b
  refine r.carry hs h g z.1 ?_ c
  refine le_trans ?_ (le_add_of_nonneg_right (div_nonneg p.residual h.1.le) :
    p.C*p.v*B ≤ p.charge B)
  refine (SourceRows.increment z.2 h.1 p.vol).trans_eq ?_
  field_simp [h.1.ne']

end Grid

end
end YMCS.Torus.Vacuum.Comparison
