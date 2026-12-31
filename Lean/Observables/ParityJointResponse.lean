import ParityJointDensity
import ParityMeanCancel
import ParityResponseFields
/-!
# The signed correction as one five-term response

The entries for the phase, two marks and their mixed derivatives are
defined directly by the signed step and its reference fields. All five
readings disappear after taking the common-source cancellation.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
open YMCS.Curvature.Block
variable {s : PairStep 1} (T : CoreForm s.E s.p.t 0)
open Bare Response
variable {a : PairStep.Inherited s} (v : Resolution a)
open Matching
variable {p : PairStep.Split a} (q : p.Terms)

def signedFields (p : PairStep.Split a) : ResponseFields (Modes s.l s.M) where
  H := law_colourForm s T
  X := evenPart s T (p.ref.g 0)
  Y := evenPart s T (p.ref.g 1)
  XY := evenPart s T p.prior
  HX := oddPartAt s T (p.ref.δ 0)
  HY := oddPartAt s T (p.ref.δ 1)
  HXY := oddPartAt s T (fun U => a.field 0 U - p.prior U)

set_option maxHeartbeats 1000000 in
theorem physical_response (e : q.Shared) :
    q.total = (signedFields T p).read (cutLaw s) := by
  have u := direct_left (s := s.other (p.ref.fixed 0) (p.ref.small 1)) T q.right (p.ref.real 0)
  have w := direct_right (s := s.other (p.ref.small 0) (p.ref.fixed 1)) T q.left (p.ref.real 1)
  have b : q.incoming = (∫ X, (signedFields T p).HXY X ∂cutLaw s) +
      cov (cutLaw s) (signedFields T p).X (signedFields T p).HY +
      cov (cutLaw s) (signedFields T p).Y (signedFields T p).HX := by
    rw [PairStep.Split.Terms.incoming,carry_formula T q.differenceMean,u,w]
    rfl
  rw [PairStep.Split.Terms.total,b,density_matrix e T,physical_density,ResponseFields.read]
  simp only [signedFields]
  ac_rfl

include T in
theorem independent (e : q.Shared) {q' : p.Terms} (e' : q'.Shared) :
    q.total = q'.total :=
  (physical_response T q e).trans (physical_response T q' e').symm

#print axioms physical_response
#print axioms independent
end YMCS.Torus.ParityClover.Flow
end
