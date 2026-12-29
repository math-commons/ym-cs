import RealInterval
import CenteredGerm

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open scoped Classical
noncomputable section

open Ward Ward.Path Ward.Link Torus Torus.Cells
variable {M : Shape} {J : Type*} (l : ℕ+) {μ C ρ : ℝ} (hm : 0 < μ)

/-- The interval length l is arbitrary. The input on the scalar side
is local gauge invariance of the actual SU(2) germ on real links. -/
theorem invariant_interval (A : Axis → Links (fine l M) (Series J))
    (p : J → Point M 1) (F : Site (fine l M) → Series (Letter (fine l M)))
    (hc : 0 ≤ C)
    (link : ∀ a y j, cost (w (corner l ∘ p) hm.le {resize (Path.ratio l) (locate y)})
      (A a y j) ≤ min 1 (C*Path.ratio l))
    (face : ∀ a y j h, cost (w (corner l ∘ p) hm.le {resize (Path.ratio l) (locate y)})
      (curl (A a) y j h) ≤ C * Path.ratio l * Path.ratio l)
    (hρ : ρ ≠ 0) (center : ∀ x, Scalar.value (F x) 0 = 0)
    (gauge : ∀ x, Link.Gauge (F x) ρ)
    (P : Arrow (Site (fine l M)) (Letter (fine l M)) (Site M) J)
    (dest : P.dest = parent l M) (rows' : P.rows = atSlot tail axis color A) :
    Moves P (fun x => w (locate ∘ tail) hm.le {locate x})
      (fun y => w p hm.le {locate y}) F (charge μ C * Path.ratio l) := by
  refine physical l hm tail axis color A p F hc link face ?_ P dest rows'
  intro x
  let g : Column (fine l M) → Series J := fun j => Path.gauge x j.1 (A j.2)
  exact Link.full hρ (gauge x) (center x) _ g

end
end YMCS.AnalyticHistory
