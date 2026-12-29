import LoopTimeSwapTogether
/-!
# Signed endpoint estimate on the matched thermal schedule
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

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Swap
open LengthChange (Port rect)
open BoxControl (cut)
open InfiniteBox (large)
open Padding (Together)
open Chains (Chain Delay)
variable {a b r s t n m : ℕ}

variable (x : Chain u) (e : (u : Filter Index) ≤ tower)
variable (prep : Prepared (u : Filter Index) l μ Prod.fst Prod.snd)

def back (C : Family) (i : Index) : ℕ → Spatial (short i.2 i.1) :=
  resize (cut i.2 (3*i.1)) ∘ (C i)

def row (C : Family) (l : ℕ) (i : Index) := window l (Bath.step i.2) (x.fn C l i)

def mass (C : Family) (l : ℕ) (i : Index) (p : 0 < i.1) :=
  let h := onBrief x i p l (back C i)
  |(Rectangle.finite l (Rectangle.brief i p) h h).re|

variable (C : Family)

theorem measured (l : ℕ) (i : Index) (p : 0 < i.1)
    (q : fit (cut i.2 (3*i.1)) (track x i))
    (v : ∀ j, LinkRP.margin (cut i.2 (3*i.1)) 2 (anchor x (short i.2 i.1) i j) ∧
      Together (anchor x (short i.2 i.1) i j) (anchor x (Bath.volume i) i j)) :
    secondDifference (row x C l i) (2*i.1) ≤ bill l i.1 i.2 * mass x C l i p := by
  have s := cost (C i) (track x i) i.2 l x.final.source.data (cut i.2 (3*i.1+3*i.1))
    (cut_size i.2 p) q (fun j => (v j).2) (fun j => (v j).1)
  have y := jump l (x.continuous C l i) _ _ (Bath.step i.2) i.1 (width i.2 p)
    ((width_next i.2 i.1).trans (congrArg (· + Bath.step i.2) (width i.2 p).symm))
  rw [row,← y,bill,InfiniteBox.fee,Padding.toll,Padding.toll,
    show 3*i.1+3*i.1-3*i.1 = 3*i.1 by omega,
    show large i.1-(3*i.1+3) = 3*i.1+3*i.1 by unfold large;omega]
  simp only [mass,chain_on_cube,chain_on_brief]
  exact s

end Swap
end Mixed

#print axioms Mixed.Swap.measured

end YMCS.Torus.WilsonLoop.Time
