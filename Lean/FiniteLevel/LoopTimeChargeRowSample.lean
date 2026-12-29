import LoopTimeChargeRowResponse
/-!
# Sample a single angular current across the entire common grid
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

def gridRow (G : Grid I) (j : I) (w : Tape ℝ) : SpinDates (G.box j) :=
  retime (fun t => (G.round j t : Stamp (G.box j))) w

def rowSample (G : Grid I) (k m : ℕ) (w : Tape ℝ) (j : I) :=
  rowResponse (G.beta j) k m (gridRow G j w)

def spinSample (G : Grid I) (k m : ℕ) (w : Tape ℝ) (j : I) :=
  expectation (G.beta j) k
    (fun U => reading (Spatial.winding (G.box j) 1) 0 (wilsonPoly m) U *
      spatialRow (gridRow G j w) U)

lemma row_error (h : G.Grows f) (k m : ℕ) {w : Tape ℝ} (b : ∀ u ∈ w, u.1 ≠ 0) :
    ∀ᶠ j in f, |m * (spinSample G k m w j).re + rowSample G k m w j| ≤
      Real.exp 4 / Real.sqrt (lengthOverBeta G j) := by
  filter_upwards [h.even,h.thermal,distinct_marks h b] with j d r z
  apply row_screening d r
  intro x a
  obtain ⟨u,v,rfl⟩ := List.mem_map.mp a
  intro b
  exact z (List.mem_map.mpr ⟨(G.round j u.1,u.2),List.mem_map.mpr ⟨u,v,rfl⟩,b⟩)

end Charge

#print axioms Charge.row_error

end YMCS.Torus.WilsonLoop.Time
