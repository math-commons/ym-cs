import ParityResponsePhase
import ParityJointResponse
import ParityHighRemoval
/-!
# Removing conditioning at any signed step

The price retains separate row weights for the two ordinary marks,
their phase variations, the inherited pair and its phase variation.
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
open YMCS.Conditioned Carry
variable {p : PairStep.Split a} (q : p.Terms)

include q in
theorem signed_growth :
    ResponseBound (signedFields T p) (owners s)
      (Carry.weight p.leaf) (Carry.weight p.leaf) (Carry.weight p.bond)
      (Carry.weight p.smallLeaf) (Carry.weight p.smallLeaf) (Carry.weight p.smallBond) := by
  have X := both_mark (s := s.other (p.ref.fixed 0) (p.ref.fixed 1)) T q.realPair
  have U := both_bond T q.realMean
  have V := both_mark (s := s.other (p.ref.small 0) (p.ref.fixed 1)) T q.left 0
  have W := both_mark (s := s.other (p.ref.fixed 0) (p.ref.small 1)) T q.right 1
  have Z := both_bond T q.differenceMean
  exact ⟨phase_growth T q.realMean,(X 0).1,(X 1).1,U.1,V.2,W.2,Z.2⟩

def releaseCost (p : PairStep.Split a) :=
  responseCost (escape s) (owners s * YMCS.Conditioned.base Colour.Triple) (owners s)
    (Carry.weight p.leaf) (Carry.weight p.leaf) (Carry.weight p.bond)
    (Carry.weight p.smallLeaf) (Carry.weight p.smallLeaf) (Carry.weight p.smallBond)

def released (p : PairStep.Split a) :=
  (signedFields T p).read (YMCS.Conditioned.full (Free s.l s.M) Colour.Triple)

theorem release_error (e : q.Shared) (small : escape s ≤ 1) :
    |q.total - released T p| ≤ releaseCost p := by
  rw [physical_response T q e]
  exact (signed_growth T q).release (zero_lt_one.trans_le (contains_unit q.realMean)) small

#print axioms signed_growth
#print axioms release_error
end YMCS.Torus.ParityClover.Flow
end
