import LoopTimeTileFull
/-!
# Matched infinite-volume continuum Wilson operators for rectangles and arbitrary splices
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

variable {r t : ℕ} {f : Filter Index} [f.NeBot] [CompleteSpace E]
    (e : f ≤ tower) (h : (experiment C).HasLimit f l S) (A : Model S E)
    (few : Economical u v)

def Fits (u v : Index → ℕ) := ∀ᶠ i in tower,
  u i ≤ (Bath.cube i.2 i.1 0).val ∧ v i ≤ (Bath.cube i.2 i.1 1).val

variable (g : Fits u v) {z : ∀ i : Index, Plane.Base (Bath.cube i.2 i.1)}

include e h few g

theorem box (y : ∀ᶠ i in tower, C i r = Spatial.box (z i) (u i) (v i)) :
    A.M r = 1 := by
  refine unit_operator e h A few ?_
  filter_upwards [g,y] with i p q
  rw [q]
  exact Covered.box _ p.1 p.2

theorem modify (y : ∀ᶠ i in tower, ∀ U, ‖(C i r).value U - (C i t).value U‖^2 ≤
    2 * (1 - ((Spatial.box (z i) (u i) (v i)).value U).re)) :
    A.M r = A.M t := by
  refine same e h A few ?_
  filter_upwards [g,y] with i p q
  exact Covered.change _ _ (z i) p.1 p.2 q

theorem splice (y : ∀ᶠ i in tower, ∃ (v₁ w : List Dir) (g : (C i t).word = v₁ ++ w)
    (j : (links (1 : Field (Bath.cube i.2 i.1))).endAt (C i t).point v₁ =
      (Spatial.box (z i) (u i) (v i)).point), (C i r).toContour =
        (C i t).splice (Spatial.box (z i) (u i) (v i)).toContour g j) :
    A.M r = A.M t := by
  refine modify e h A few g (z:=z) ?_
  filter_upwards [y] with i q U
  obtain ⟨_,_,j,k,a⟩ := q
  rw [a]
  exact Contour.splice_bound _ _ _ _ U

end Tile

#print axioms Tile.box
#print axioms Tile.modify
#print axioms Tile.splice

end YMCS.Torus.WilsonLoop.Time
