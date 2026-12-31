import ParityReentryOutput
import ParityReentryCenter
/-!
# Carrying the Gaussian state through the same join as the signed fields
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
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}

theorem SchurEdge.transfer_next {f g f' g' : Frame r X z} (a : f = f') (b : g = g')
    {K : SchurEdge f g} {K' : SchurEdge f' g'} (c : HEq K K') (u : f'.Response) :
    Frame.transfer b (u.advance K'.K) = (Frame.transfer a u).advance K.K := by
  subst f' g'
  cases eq_of_heq c
  rfl

theorem Frame.at_splice {f g : Frame r X z} (k : ℕ → Frame r X z)
    (u : ∀ i, (k i).Response) {a b : ℕ} (n : a = b) (x : f = k a) (y : g = k b) :
    Frame.transfer (x.trans ((congrArg k n).trans y.symm)) (Frame.transfer y (u b)) =
      Frame.transfer x (u a) := by
  subst b f g
  rfl

namespace Linked
variable (t : Linked r X ρ initial h) (ht : 0 < τ) (q : t.Readings)
    (i j : Fin (h.n+1))

def kernel := ((t.edge i).edgeOf ht ((t.edge i).form (t.pairCores q i))).K

theorem local_next (n : i.val+1 = j.val) (u : (t.frame 0).Response) :
    Frame.transfer (t.join i j n) (t.localState ht q j u) =
      (t.localState ht q i u).advance (t.kernel ht q i) := by
  have e := Frame.at_splice t.frame ((t.schur ht (t.pairCores q)).carried u)
    n (t.after i) (t.before j)
  rw [SchurPath.carried_next] at e
  exact e.trans (SchurEdge.transfer_next (t.before i) (t.after i)
    (t.schur_at ht (t.pairCores q) i).symm _)

#print axioms SchurEdge.transfer_next
#print axioms Frame.at_splice
#print axioms local_next
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
