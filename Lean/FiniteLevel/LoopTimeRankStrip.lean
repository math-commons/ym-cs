import LoopTimeRankAnchor
/-!
# One continuous strip realizes both thermal rank tests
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

namespace Rank
open BoxControl (cut full arm)
open InfiniteBox (periods large sheet)
open Chains (Chain Delay)
variable {m n r d : ℕ}

open Swap (anchor coords track mixed resize)
open Padding (Together)
open BoxControl (unit)
open LengthChange (Port)

variable (C : Family) (l : ℕ) (i : Index)

def briefField (x : Chain u) :=
  mixed (resize (cut i.2 (span i.1)) ∘ C i) (track x i) i.2 l
    x.final.source.data (anchor x (thin i.2 i.1) i)

def strip (x : Chain u) : Port (BoxControl.full i.2 (large i.1)) (BoxControl.full i.2 (large i.1)) (cut i.2 (span i.1)) → ℂ :=
  Swap.panel (C i) (track x i) i.2 l x.final.source.data (anchor x (thin i.2 i.1) i)

lemma strip_cont (x : Chain u) : Continuous (strip C l i x) := Swap.panel_cont ..

lemma brief_identity (x : Chain u) (p : 0 < i.1) :
    let D : ℕ → Spatial (thirdBox i p).shape := resize (cut i.2 (span i.1)) ∘ C i
    Rectangle.tr (i:=thirdBox i p) (x.delay.tick i)
      (read D (x.tape i) * Rectangle.evaluate x.final l (thirdBox i p)) = briefField C l i x := by
  dsimp only
  rw [Rectangle.evaluate,Rectangle.tr_mul,Rectangle.as_read,Rectangle.look_tr]
  rfl

variable {C l i}

def front (i : Index) := (↑(cut i.2 (span i.1)+1):ℤ)

open LengthChange (rect)
def Placed {a b t : ℕ} (e : t = r+1+(r+1+r)) (F : Port a b r → ℂ)
    (G : Field (rect a b r r) → ℂ) (H : Field (rect a b t t) → ℂ) : Prop :=
  (∀ U, F (Plane.early (N:=rect a b r r) (LengthChange.count a b r r) U) = G U) ∧
  ∀ U, F (Padding.segment (N:=rect a b t t) e
    (Plane.early (N:=rect a b t t) (LengthChange.count a b t t) U)) = H U

lemma strip_pair (e : (u : Filter Index) ≤ tower)
    (b : Prepared (u : Filter Index) l μ Prod.fst Prod.snd) (C : Family) (x : Chain u) :
    ∀ᶠ i in (u : Filter Index),
      Placed (triple i) (strip C l i x) (briefField C l i x)
        (Corridor.tr (front i) (x.fn C l i)) := by
  filter_upwards [fit_all x b,together x e b] with i p q
  refine ⟨Swap.short_panel (C i) (track x i) i.2 l x.final.source.data p (fun j => (q j).1),?_⟩
  rw [Swap.chain_on_cube]
  exact Swap.long_panel (C i) (track x i) i.2 l x.final.source.data (triple i) p (fun j => (q j).2) (fun j => (q j).1)

end Rank
end Mixed

#print axioms Mixed.Rank.strip_cont
#print axioms Mixed.Rank.brief_identity
#print axioms Mixed.Rank.strip_pair

end YMCS.Torus.WilsonLoop.Time
