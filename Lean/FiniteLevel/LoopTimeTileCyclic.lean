import LoopTimeTileVacuum
import LoopTimeWindow
/-!
# Equality on the closed Wilson subspace generated at a single time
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

variable {I : Type} {G : Grid I} {f : Filter I} {x : ∀ i, Plane.Base (G.box i)}
variable {a b : I → ℕ} {r t : ℕ} {Q : ProbabilityMeasure TraceBox}

variable [f.NeBot] [CompleteSpace E] (p : G.Spacing f) (h : G.HasLimit f l S) (A : Model S E)

def cyclic : Submodule ℂ E :=
  (Submodule.span ℂ (Set.range (fun w => A.block w A.vacuum))).topologicalClosure

omit [f.NeBot] in
lemma packet_mem (w : List ℕ) : A.block w A.vacuum ∈ cyclic A :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w,rfl⟩)

omit [f.NeBot] in
lemma rotate (r : ℕ) (w : List ℕ) (v : E) :
    A.M r (A.block w v) = A.block w (A.M r v) :=
  DFunLike.congr_fun (A.mark_commutes r w).eq v

omit [f.NeBot] in
lemma cyclic_zero (B : E →L[ℂ] E) (b : ∀ w, B (A.block w A.vacuum) = 0) :
    cyclic A ≤ B.ker := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) B.isClosed_ker
  rintro _ ⟨w,rfl⟩
  exact b w

include h p
theorem cyclic_equiv (z : Nearby G f r t) {v : E} (y : v ∈ cyclic A) : A.M r v = A.M t v := by
  apply sub_eq_zero.mp
  refine cyclic_zero A (A.M r - A.M t) ?_ y
  intro w
  rw [_root_.sub_apply,rotate,rotate,same_vector p h A z,sub_self]

theorem cyclic_identity (u : Small G f a b)
    (z : ∀ᶠ i in f, G.loops i r = Spatial.box (x i) (a i) (b i))
    {v : E} (y : v ∈ cyclic A) : A.M r v = v := by
  apply sub_eq_zero.mp
  refine cyclic_zero A (A.M r - 1) ?_ y
  intro w
  rw [_root_.sub_apply,rotate,vacuum p h A u z,one_apply_eq_self,sub_self]

end Tile

#print axioms Tile.packet_mem
#print axioms Tile.rotate
#print axioms Tile.cyclic_zero
#print axioms Tile.cyclic_equiv
#print axioms Tile.cyclic_identity

end YMCS.Torus.WilsonLoop.Time
