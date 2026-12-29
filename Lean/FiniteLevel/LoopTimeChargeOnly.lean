import LoopTimeChargeMiddleLimit
/-!
# Each label may be an eventually exact winding on a common grid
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

namespace Charge
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}

def OnlyWinds (G : Grid I) (f : Filter I) : Prop := ∀ i, Winds G f i

def marks (N : Shape) (w : Tape ℤ) : List (Stamp N) :=
  w.map (fun p => (p.1:Stamp N))

lemma read_winding {C : ℕ → Spatial N} {w : Tape ℤ}
    (h : ∀ p ∈ w, C p.2 = Spatial.winding N 1) (U : Field N) :
    Time.read C w U = along (Spatial.winding N 1) (marks N w) U := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [read_cons,h p List.mem_cons_self,ih (fun _ q => h _ (List.mem_cons_of_mem _ q))]
    rfl

lemma OnlyWinds.reading (z : OnlyWinds G f) (w : Tape ℝ) :
    ∀ᶠ j in f, ∀ p ∈ retime (G.round j) w, G.loops j p.2 = Spatial.winding (G.box j) 1 := by
  induction w with
  | nil => simp [retime]
  | cons p w ih =>
    filter_upwards [z p.2,ih] with j h g
    intro r a
    rcases List.mem_cons.mp a with rfl|b
    · exact h
    exact g _ b

end Charge

#print axioms Charge.read_winding
#print axioms Charge.OnlyWinds.reading

end YMCS.Torus.WilsonLoop.Time
