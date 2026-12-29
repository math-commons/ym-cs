import LoopTimeSwapPin
/-!
# Mixed strip readings on the short period and after either temporal padding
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

def slide (d : ℤ) (f : Field N → ℂ) (U : Field N) := f (shiftBy d U)

def mixed (D : ℕ → Spatial N) (w : Tape ℤ) (z : Mesh 1)
    (l : ℕ) (P : Plan m) (A : Fin m → Site N) := read D w * entry z l P A

variable (D : ℕ → Spatial (rect a b t t)) (w : Tape ℤ)
variable (z : Mesh 1) (l : ℕ) (P : Plan m)
variable {A : Fin m → Site (rect a b r r)} {B : Fin m → Site (rect a b t t)}

def panel (A : Fin m → Site (rect a b r r)) (X : Port a b r) :=
  Bath.strip r D w X * InfiniteBox.inset z l P A X

lemma panel_cont : Continuous (panel D w z l P A) :=
  (strip_cont _ _ _).mul ((InfiniteBox.entry_cont ..).comp LinkRP.fill_cont)

lemma short_strip (q : fit r w) (U : Field (rect a b r r)) :
    Bath.strip r D w (Plane.early (N:=rect a b r r) (LengthChange.count a b r r) U) =
      read (resize r ∘ D) w U := by
  induction w with
  | nil => rfl
  | cons x w h =>
    let j : Fin (r+1+r+1) := ⟨(tap r x.1).val,by have := (tap r x.1).isLt;omega⟩
    change (D x.2).eval (Plane.links (N:=rect a b r r) (LengthChange.count a b r r) U j) *
      Bath.strip r D w _ = (resize r (D x.2)).eval (slice (N:=rect a b r r) x.1 U) *
        read (resize r ∘ D) w U
    rw [clock_short,h (fun y p => q y (List.mem_cons_of_mem _ p)),resized,
      show (j.val:ℤ) = x.1 from tap_value (q x List.mem_cons_self)]

lemma short_panel (q : fit r w) (g : ∀ j, LinkRP.margin r 2 (A j)) (U : Field (rect a b r r)) :
    panel D w z l P A (Plane.early (N:=rect a b r r) (LengthChange.count a b r r) U) =
      mixed (resize r ∘ D) w z l P A U := by
  rw [panel,short_strip D w q,InfiniteBox.inset,InfiniteBox.entry_early _ g]
  rfl

lemma address (c : ℕ) : Sewing.atTime N c = Plane.join 0 ((c:ℤ):Stamp N) := by
  funext j
  fin_cases j <;> simp [Sewing.atTime,Plane.join]

lemma entry_slide (c : ℕ) (Z : Fin m → Site N) (U : Field N) :
    entry z l P (fun j => Z j + Sewing.atTime _ c) U =
      entry z l P Z (shiftBy (c:ℤ) U) := by
  unfold entry shiftBy
  apply prod_congr rfl
  intro j _
  rw [Q,Q,Y_slide,address]
  rfl

lemma long_panel (e : t = s+1+(r+1+n)) (q : fit r w) (p : ∀ j, Together (A j) (B j))
    (g : ∀ j, LinkRP.margin r 2 (A j)) (U : Field (rect a b t t)) :
    panel D w z l P A (Padding.segment (N:=rect a b t t) e
      (Plane.early (LengthChange.count a b t t) U)) =
      slide (s+1:ℕ) (mixed D w z l P B) U := by
  rw [panel,strip_shift D e w q,InfiniteBox.placed_inset e p g,entry_slide,read_move]
  rfl

end Swap
end Mixed

#print axioms Mixed.Swap.panel_cont
#print axioms Mixed.Swap.short_strip
#print axioms Mixed.Swap.short_panel
#print axioms Mixed.Swap.address
#print axioms Mixed.Swap.entry_slide
#print axioms Mixed.Swap.long_panel

end YMCS.Torus.WilsonLoop.Time
