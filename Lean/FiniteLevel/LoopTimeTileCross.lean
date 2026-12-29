import LoopTimeTileShortArea
/-!
# A finite area estimate with two-sided signed spectators isolated by one empty strip
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

open YMCS.Marked.FiniteLevel.Flow
open LengthChange (Port)
variable {a b r : ℕ}
variable {F : Plane.Links (LengthChange.rect a b r r) → ℂ}

open Vacuum.Forest LocalDet Near
variable {L : Strips.History (LengthChange.rect a b r s)}

def Covered (F : Plane.Links N → ℂ) (n m : ℕ) :=
  n ≤ (N 0).val ∧ m ≤ (N 1).val ∧ Continuous F ∧
    ∃ x : Plane.Base N, ∀ U, ‖F (slice 0 U)‖^2 ≤
      2 * (1 - ((Spatial.box x n m).value U).re)

theorem cross (e : Halving.ready (LengthChange.rect a b r r) β)
    (d : EvenBox (LengthChange.rect a b s s))
    {D : ℝ} (g : Prices 1 D) (l : ℕ) (p : Covered F n m) (u : Strips.behind r L) :
    ‖across β l F L‖^2 ≤
      (64 * Real.exp (Mirror.fee l D) * ((n:ℝ)*m / β)) * Strips.weight β l a b r s := by
  obtain ⟨j,k,h,x,y⟩ := p
  have v : 1 ≤ β := by have := e.2.1;linarith
  exact (bridge e.1 d v l h u).trans
    (mul_le_mul_of_nonneg_right (lag_area e g l h j k y) (Strips.weight_pos (zero_le_one.trans v) ..).le)

end Tile

#print axioms Tile.cross

end YMCS.Torus.WilsonLoop.Time
