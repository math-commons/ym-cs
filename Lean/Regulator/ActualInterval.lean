import UniformHistory
import CellTransfer

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open scoped Classical
noncomputable section

variable {I X K J : Type*} [Fintype I]

def Moves (P : Arrow I X K J) (W : I → Weight (X →₀ ℕ)) (V : K → Weight (J →₀ ℕ))
    (F : I → Series X) (a : ℝ) :=
  ∀ b : ℝ, 0 ≤ b → (∀ x, cost (W x) (F x) ≤ b) →
    ∀ y, cost (V y) (P.run F y) ≤ a*b

theorem fromRow (P : Arrow I X K J) (F : I → Series X) (y : K) :
    P.run F y = trim
      (∑ x ∈ univ.filter (fun x => P.dest x = y), subst (F x) P.rows) := by
  rw [map_sum]
  rfl

open Ward Ward.Path Torus Torus.Cells

variable (l : ℕ+) {M : Shape}

variable {ι : Type*} [Fintype X] {μ C : ℝ} (hm : 0 < μ)
    (z : X → Site (fine l M)) (i : X → Axis) (k : X → ι)
    (A : ι → Links (fine l M) (Series J))
    (p : J → Point M 1) (F : Site (fine l M) → Series X)
variable (hc : 0 ≤ C)
    (link : ∀ a y j, cost (w (corner l ∘ p) hm.le {resize (ratio l) (locate y)})
      (A a y j) ≤ min 1 (C*ratio l))
    (face : ∀ a y j h, cost (w (corner l ∘ p) hm.le {resize (ratio l) (locate y)})
      (curl (A a) y j h) ≤ C * ratio l * ratio l)
    (laws : ∀ x, Laws (F x) (atSlot z i k A) (gradSlot z i k x A) 4)

include hc link face laws in
theorem physical (P : Arrow (Site (fine l M)) X (Site M) J)
    (dest : P.dest = parent l M) (rows' : P.rows = atSlot z i k A) :
    Moves P (fun x => w (locate ∘ z) hm.le {locate x})
      (fun y => w p hm.le {locate y}) F (charge μ C * ratio l) := by
  intro b hb old y
  rw [fromRow,dest,rows']
  refine (no_loss _ _).trans ?_
  have result := transfer l hm z i k A p F hc link face laws old hb y
  unfold carry at result
  convert result using 3
  congr 2
  ext a
  simp only [mem_filter]

end
end YMCS.AnalyticHistory
