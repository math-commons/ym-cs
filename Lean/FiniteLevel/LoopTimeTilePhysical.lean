import LoopTimeTileOuter
/-!
# Exact effect of the edit after the contact projection and in finite time windows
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

open Transfer
omit [f.NeBot] in
lemma on_right {u v : List ℕ} (eq : A.block u A.vacuum = A.block v A.vacuum)
    (w : Schedule) (d : ℝ≥0) :
    A.physical (w ++ [(d,u)]) = A.physical (w ++ [(d,v)]) := by
  induction w with
  | nil =>
    rw [List.nil_append,List.nil_append,A.physical_step,A.physical_step]
    simp only [Model.physical,project_mem A.flow (invariant_mem _ A.fixed),eq]
  | cons z w ih =>
    obtain ⟨t,m⟩ := z
    rw [List.cons_append,List.cons_append,A.physical_step,A.physical_step,ih]

omit [f.NeBot] in
lemma in_window {u v : List ℕ} (eq : A.block u A.vacuum = A.block v A.vacuum)
    (d : ℝ≥0) : A.window u d A.vacuum = A.window v d A.vacuum := by
  rw [A.window_vacuum,A.window_vacuum,← A.block_action,← A.block_action]
  unfold Model.vacuum at eq
  rw [eq]

include p h
theorem physical_equiv (z : Nearby G f r t) (m : List ℕ) (w : Schedule) (d : ℝ≥0) :
    A.physical (w ++ [(d,r::m)]) = A.physical (w ++ [(d,t::m)]) ∧
    A.window (r::m) d A.vacuum = A.window (t::m) d A.vacuum := by
  have e : A.block (r::m) A.vacuum = A.block (t::m) A.vacuum :=
    cyclic_equiv p h A z (packet_mem A m)
  exact ⟨on_right A e w d,in_window A e d⟩

theorem physical_erase (u : Small G f a b)
    (z : ∀ᶠ i in f, G.loops i r = Spatial.box (x i) (a i) (b i))
    (m : List ℕ) (w : Schedule) (d : ℝ≥0) :
    A.physical (w ++ [(d,r::m)]) = A.physical (w ++ [(d,m)]) ∧
    A.window (r::m) d A.vacuum = A.window m d A.vacuum := by
  have e : A.block (r::m) A.vacuum = A.block m A.vacuum :=
    cyclic_identity p h A u z (packet_mem A m)
  exact ⟨on_right A e w d,in_window A e d⟩

end Tile

#print axioms Tile.on_right
#print axioms Tile.in_window
#print axioms Tile.physical_equiv
#print axioms Tile.physical_erase

end YMCS.Torus.WilsonLoop.Time
