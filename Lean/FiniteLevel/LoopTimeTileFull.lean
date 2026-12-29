import LoopTimeTileReading
/-!
# Full dynamical operator identities for sublinear-area edits on the matched grids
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

include e h few
theorem same (z : ∀ᶠ i in tower, Covered (N:=(experiment C).box i)
    (fun X => (C i r).eval X - (C i t).eval X) (u i) (v i)) : A.M r = A.M t := by
  apply A.test_eq
  intro w
  have k := on_tower C l w _ z few
  refine sub_eq_zero.mp
    (tendsto_nhds_unique_of_eventuallyEq
      ((h.all ((0,r)::w)).sub (h.all ((0,t)::w))) (k.mono_left e) ?_)
  exact Eventually.of_forall fun i => subtract _ _ _ i r t

theorem unit_operator (z : ∀ᶠ i in tower, Covered (N:=(experiment C).box i)
    (fun X => (C i r).eval X - 1) (u i) (v i)) : A.M r = 1 := by
  apply A.test_one
  intro w
  have k := on_tower C l w _ z few
  refine sub_eq_zero.mp
    (tendsto_nhds_unique_of_eventuallyEq
      ((h.all ((0,r)::w)).sub (h.all w)) (k.mono_left e) ?_)
  exact Eventually.of_forall fun i => subtract_unit _ _ _ i r

end Tile

#print axioms Tile.same
#print axioms Tile.unit_operator

end YMCS.Torus.WilsonLoop.Time
