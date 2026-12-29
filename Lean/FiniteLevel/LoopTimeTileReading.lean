import LoopTimeTileTower
/-!
# Exact differences of real-time lattice readings with all spectators retained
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
open Bath InfiniteBox Rigid
open BoxControl (fine)
variable {C : Bath.Family} {x : ℝ} {u v : Index → ℕ}

variable {I : Type} (G : Grid I) (l : ℕ) (w : Tape ℝ) (i : I)

lemma subtract (r t : ℕ) :
    G.thermal l ((0,r)::w) i - G.thermal l ((0,t)::w) i =
      observable (G.beta i) l
        (fun X => (G.loops i r).eval X - (G.loops i t).eval X) (Model.spectators G w i) := by
  rw [Grid.thermal,Grid.sample,Grid.sample,moment,moment,retime_cons,retime_cons,
    minus_mean _ _ (read_cont _ _) (read_cont _ _)]
  refine congrArg _ (funext fun U => ?_)
  rw [read_cons,read_cons,← sub_mul]
  simp only [Grid.round,zero_div,Int.floor_zero,Int.cast_zero]
  rfl

lemma subtract_unit (r : ℕ) :
    G.thermal l ((0,r)::w) i - G.thermal l w i =
      observable (G.beta i) l
        (fun X => (G.loops i r).eval X - 1) (Model.spectators G w i) := by
  rw [Grid.thermal,Grid.sample,Grid.sample,moment,moment,retime_cons,
    minus_mean _ _ (read_cont _ _) (read_cont _ _)]
  refine congrArg _ (funext fun U => ?_)
  rw [read_cons,sub_mul,one_mul]
  simp only [Grid.round,zero_div,Int.floor_zero,Int.cast_zero]
  rfl

end Tile

#print axioms Tile.subtract
#print axioms Tile.subtract_unit

end YMCS.Torus.WilsonLoop.Time
