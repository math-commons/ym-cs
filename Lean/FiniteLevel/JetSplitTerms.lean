import JetSplitPrefix
import JetStationaryPair
/-!
# Five Gaussian expressions at a general complex edge
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep
open Carry
variable {k : ℤ} (s : PairStep k)

open YMCS.Curvature.Scales Inherited
variable {s} {a : Inherited s}


/-- Real reference fields and the smaller complex differences
at the same sites of the same signed conditional measure. -/
structure Split (a : Inherited s) where
  leaf : ℝ
  smallLeaf : ℝ
  bond : ℝ
  smallBond : ℝ
  ref : ReferencePair s leaf smallLeaf
  prior : Field (Cells.fine s.l s.M) → ℂ
  carry : s.TestField 0 prior bond
  real : s.noPhase prior
  inherited : s.TestField 0 (fun U => a.field 0 U - prior U) smallBond

namespace Split
/-- The real fields couple to the phase of the density. Each difference
from a real reference occurs only once, against the principal Gaussian.
The term with two differences goes into the error estimate. -/
structure Terms (p : Split a) where
  realMean : Resolution (s.carryOne p.carry)
  differenceMean : Resolution (s.carryOne p.inherited)
  realPair : Resolution (s.otherCarry (p.ref.fixed 0) (p.ref.fixed 1))
  right : Resolution (s.otherCarry (p.ref.fixed 0) (p.ref.small 1))
  left : Resolution (s.otherCarry (p.ref.small 0) (p.ref.fixed 1))

theorem available (p : Split a) : Nonempty (Terms p) := by
  obtain ⟨u⟩ := (s.carryOne p.carry).has_rows
  obtain ⟨v⟩ := (s.carryOne p.inherited).has_rows
  obtain ⟨w⟩ := (s.otherCarry (p.ref.fixed 0) (p.ref.fixed 1)).has_rows
  obtain ⟨x⟩ := (s.otherCarry (p.ref.fixed 0) (p.ref.small 1)).has_rows
  obtain ⟨y⟩ := (s.otherCarry (p.ref.small 0) (p.ref.fixed 1)).has_rows
  exact ⟨⟨u,v,w,x,y⟩⟩

namespace Terms
variable {p : Split a} (v : Terms p)

def density := v.realMean.densityMean + v.realPair.densityResponse
def incoming := v.differenceMean.carryBase.im + v.right.directBase.im + v.left.directBase.im
def total := v.density + v.incoming

end Terms

#print axioms available
#print axioms Terms.total
end Split
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
