import LoopTimeTileIsolate
/-!
# Ambient lattice comparison including simultaneous insertions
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

def observable (β : ℝ) (l : ℕ) (F : Plane.Links N → ℂ) (L : Strips.History N) :=
  expectation β l (fun U => F (slice 0 U) * Layer.eval L U)

theorem localized (q : LengthChange.rect a b r s = N)
    (e : Halving.ready (LengthChange.rect a b r r) β)
    (d : EvenBox (LengthChange.rect a b s s))
    {D : ℝ} (g : Prices 1 D) (l : ℕ)
    {H : Plane.Links N → ℂ} {L : Strips.History N}
    (p : Covered H n m) (u : Spare r L) :
    ‖observable β l H L‖^2 ≤
      (64 * Real.exp (Mirror.fee l D) * ((n:ℝ)*m / β)) * Strips.weight β l a b r s := by
  subst N
  obtain ⟨J,V,c,w,j,h⟩ := isolate u
  have y := cross e d g l (p.mul c w).clipped j
  simp only [observable,h,← mul_assoc]
  exact y

end Tile

#print axioms Tile.localized

end YMCS.Torus.WilsonLoop.Time
