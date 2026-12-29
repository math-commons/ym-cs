import ActualInterval
import AngleGerm

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open scoped Classical
noncomputable section

open Ward Ward.Path Ward.Link Torus Torus.Cells
variable {M : Shape} {J : Type*} (l : ℕ+) {μ C ρ : ℝ} (hm : 0 < μ)

def tail (e : Letter M) : Site M := e.1.1
def axis (e : Letter M) : Axis := e.1.2
def color (e : Letter M) : Axis := e.2

/-- The interval length l is arbitrary. The input on the scalar side
is local gauge invariance of the actual SU(2) germ on real links. -/
theorem real_interval (A : Axis → Links (fine l M) (Series J))
    (p : J → Point M 1) (F : Site (fine l M) → Series (Letter (fine l M)))
    (hc : 0 ≤ C)
    (link : ∀ a y j, cost (w (corner l ∘ p) hm.le {resize (Path.ratio l) (locate y)})
      (A a y j) ≤ min 1 (C*Path.ratio l))
    (face : ∀ a y j h, cost (w (corner l ∘ p) hm.le {resize (Path.ratio l) (locate y)})
      (curl (A a) y j h) ≤ C * Path.ratio l * Path.ratio l)
    (hρ : ρ ≠ 0) (absent : ∀ x m, (slots m).card < 2 → entry m (F x) = 0)
    (gauge : ∀ x, LocalInvariant (F x) ρ ∨ AngleInvariant (F x) ρ)
    (P : Arrow (Site (fine l M)) (Letter (fine l M)) (Site M) J)
    (dest : P.dest = parent l M) (rows' : P.rows = atSlot tail axis color A) :
    Moves P (fun x => w (locate ∘ tail) hm.le {locate x})
      (fun y => w p hm.le {locate y}) F (charge μ C * Path.ratio l) := by
  refine physical l hm tail axis color A p F hc link face ?_ P dest rows'
  intro x
  let g : Column (fine l M) → Series J := fun j => Path.gauge x j.1 (A j.2)
  rcases gauge x with h|h
  · exact Link.four hρ h (absent x) _ g
  · exact Link.fourth hρ h (absent x) _ g

end
end YMCS.AnalyticHistory
