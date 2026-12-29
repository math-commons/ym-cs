import LoopTimeTilePowers
/-!
# Power-law edits on all Wilson states including compressed packets and smeared insertions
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

variable {α γ : ℝ} (p : 0 ≤ α) (q : 0 ≤ γ) (y : α + γ < 1)
    {z : ∀ i : Index, Plane.Base (Bath.cube i.2 i.1)}
include e h p q y

theorem power_box (w : ∀ᶠ i in tower, C i r = Spatial.box (z i) (side α i) (side γ i)) :
    A.M r = 1 ∧ ∀ m : List ℕ, A.compressed (r::m) = A.compressed m ∧
      ∀ d, A.window (r::m) d = A.window m d := by
  have u := box e h A (powers y) (powers_fit p q y) w
  refine ⟨u,fun m => ?_⟩
  have j : A.block (r::m) = A.block m := by
    change A.M r * A.block m = _
    rw [u,one_mul]
  simp only [Model.compressed,Model.window,j,forall_const,and_self]

theorem power_edit (w : ∀ᶠ i in tower, ∀ U, ‖(C i r).value U - (C i t).value U‖^2 ≤
    2 * (1 - ((Spatial.box (z i) (side α i) (side γ i)).value U).re)) :
    A.M r = A.M t ∧ ∀ m : List ℕ, A.compressed (r::m) = A.compressed (t::m) ∧
      ∀ d, A.window (r::m) d = A.window (t::m) d := by
  have u := modify e h A (powers y) (powers_fit p q y) w
  refine ⟨u,fun m => ?_⟩
  have j : A.block (r::m) = A.block (t::m) := by
    change A.M r * A.block m = A.M t * A.block m
    rw [u]
  simp only [Model.compressed,Model.window,j,forall_const,and_self]

end Tile

#print axioms Tile.power_box
#print axioms Tile.power_edit

end YMCS.Torus.WilsonLoop.Time
