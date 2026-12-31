import ParitySchurRead
import ParityLagSelection
import ParityJointResponse
/-!
# The two responses on the same mode space at every depth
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

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
namespace Linked
variable (t : Linked r X ρ initial h)
open Torus.ParityClover Torus.ParityClover.Flow
variable (ht : 0 < τ) (q : t.Readings) (i : Fin (h.n+1))

theorem reading_invariant (q' : t.Readings) : t.pairCores q = t.pairCores q' :=
  funext fun j => form_unique (t.pairCores q j) (t.pairCores q' j)

abbrev High := Modes l (t.edge i).w.M

def signed : ResponseFields (t.High i) :=
  signedFields (s := t.system i) (t.pairCores q i) (t.tests i)

def localState (u : (t.frame 0).Response) : (t.edge i).first.Response :=
  Frame.transfer (t.before i) ((t.schur ht (t.pairCores q)).carried u i)

def free (u : (t.frame 0).Response) : ResponseFields (t.High i) :=
  (t.localState ht q i u).fields ((t.edge i).high (t.pairCores q i))

def standard : Measure (t.High i) :=
  YMCS.Conditioned.full (Free l (t.edge i).w.M) Colour.Triple

theorem signed_step (a : t.SharedReadings q) :
    (q i).total = (t.signed q i).read (cutLaw (t.system i)) :=
  physical_response (s := t.system i) (t.pairCores q i) (q i) (a i)

theorem schur_step (u : (t.frame 0).Response) :
    (t.schur ht (t.pairCores q)).value u i = (t.free ht q i u).read (t.standard i) := by
  have e := SchurEdge.transfer (t.before i) (t.after i)
    (t.schur_at ht (t.pairCores q) i).symm ((t.schur ht (t.pairCores q)).carried u i)
  exact e.trans ((t.edge i).increment (t.pairCores q i) ht _)

#print axioms reading_invariant
#print axioms signed_step
#print axioms schur_step
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
