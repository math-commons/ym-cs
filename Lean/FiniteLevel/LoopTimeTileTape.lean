import LoopTimeTileAxis
/-!
# Time shifts of a winding in the presence of any tape of parallel windings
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

open Vacuum.Forest
variable {D cost : ℝ} (d : EvenBox N) (b : 4 ≤ β) (g : Prices 1 D)
    (w : Mirror.Funded N β l D cost) (a : Fin 2) (t : Stamp N) (u : Tape ℤ)
include d b g w

theorem tape_shift (s : ℕ) (e : s ≤ (N 2).val) :
    variation β l (moved a t s) (watches a u) ≤
      16 * Real.exp cost * ((N a.castSucc).val * (s:ℝ) / β) := by
  obtain ⟨k,z,h⟩ := (by decide : ∀ a : Fin 2, ∃ k : Axis, a.castSucc ≠ k ∧ 2 ≠ k) a
  rw [moved_eq]
  exact shift d b g w ((by decide : ∀ a : Fin 2, a.castSucc ≠ 2) a)
    (Plane.join 0 t) z h (watches_on a t z h u) (read_cont _ _) (read_le _ _) s e

theorem tape_tick :
    variation β l (moved a t 1) (watches a u) ≤
      4 * Real.exp cost * ((N a.castSucc).val / β) := by
  obtain ⟨k,z,h⟩ := (by decide : ∀ a : Fin 2, ∃ k : Axis, a.castSucc ≠ k ∧ 2 ≠ k) a
  rw [moved_eq]
  exact tick d b g w ((by decide : ∀ a : Fin 2, a.castSucc ≠ 2) a)
    (Plane.join 0 t) z h (watches_on a t z h u) (read_cont _ _) (read_le _ _)

end Tile

#print axioms Tile.tape_shift
#print axioms Tile.tape_tick

end YMCS.Torus.WilsonLoop.Time
