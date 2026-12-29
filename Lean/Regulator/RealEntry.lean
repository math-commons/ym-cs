import RealCharge
import HaarGrid
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}

open YMCS.Vertices YMCS.PhysicalScalar YMCS.PhysicalRows
variable {τ t : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A 1 1))
    {Y : Laws (fine l M)} {P Q : Parameters} {q K J : ℝ}

variable {m H : ℝ}

variable [LinearOrder (Free l M)] {a B F : ℝ} {p : Budget} {D : Window l M}
    {N : Shape} {Z : Laws N}

/-- Variant for successive interacting steps using the real centered
energy bound. Only three analytic source expansions are supplied. -/
structure RealEntry (p : Budget) (Y : Laws (fine l M)) (D : Window l M)
    (P : Parameters) (τ F B : ℝ) where
  A : Field (fine l M) → ℝ
  W : Form (Slice.bare l M τ A 1 1)
  m : ℝ
  H : ℝ
  a : ℝ
  K : ℝ
  J : ℝ
  Q : Parameters
  controls : Controls m H W
  coercive : 0 < m
  positive : 0 < a
  small : a * B ≤ F
  energy : 0 ≤ K
  centered : Centered Y F K J
  identifies : Identifies D W P.t (P.δ/P.t)
  sources : ThreeSources Y W P (a*B)
  setup : Setup P Q (a*B)
  sites : (Fintype.card (Site M):ℝ) = p.v*B^3
  cost : (2+quadCost P m K/2) * multiplicity l ≤ p.C*a^2
  shape : J ≤ p.R*a

theorem Grid.real_step {X : Laws (fine l M)} (r : Grid p Z X Y F)
    (hs : 0 ≤ heat τ P.t) (h : p.large B) (g : (1+p.a)*B ≤ F)
    (d : RealEntry p Y D P τ F B)
    (c : Checks Z X Y (D.cut.fail hs) (p.K + p.L*p.v*F) (p.d*F)) :
    Grid p Z (X.out (Cut.whole l M) hs) (Y.out D.cut hs) B ∧
    reserve p Z Y F ≤ reserve p Z (Y.out D.cut hs) B := by
  have e := real_charge d.W d.controls d.coercive d.sources d.setup r.positive
    d.identifies hs (r.physical.regular r.regular) (r.physical.run.pairs r.good).1
    r.live d.energy d.centered d.positive h.1 d.small d.sites d.cost d.shape
  exact r.carry hs h g e.1 e.2 c

end
end YMCS.Torus.Vacuum.Comparison
