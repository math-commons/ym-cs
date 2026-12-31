import ParityBondRule
import ParityReentryMove
/-!
# Transporting the pair discrepancy across consecutive frames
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

theorem RealBond.at_splice {f g : Frame r X z} (k : ℕ → Frame r X z)
    (u : ∀ i, i ≤ h.n+1 → RealBond (k i)) {a b : ℕ}
    (n : a = b) (ha : a ≤ h.n+1) (hb : b ≤ h.n+1)
    (x : f = k a) (y : g = k b) :
    RealBond.move (x.trans ((congrArg k n).trans y.symm)).symm
      (RealBond.move y.symm (u b hb)) = RealBond.move x.symm (u a ha) := by
  subst b f g
  rfl

theorem RealBond.inverse {f g : Frame r X z} (e : f = g) (y : RealBond f) :
    RealBond.move e.symm (RealBond.move e y) = y := by subst g; rfl

theorem pairGap_move {f g : Frame r X z} (e : f = g) (y : RealBond g)
    (m : g.Response) (α : ℝ) (A : g.Tangent) :
    pairGap y m α A = pairGap (RealBond.move e.symm y) (Frame.transfer e m) α
      (Frame.pullTangent e A) := by subst g; rfl

namespace Linked
variable (t : Linked r X ρ initial h) (ht : 0 < τ) (q : t.Readings)
    (i j : Fin (h.n+1))

def afterBond : RealBond (t.edge i).last :=
  (t.edge i).w.nextBond _ _ (t.onInput i) (t.priorBond i) (t.edge i).exactStep

theorem bond_next (n : i.val+1 = j.val) :
    RealBond.move (t.join i j n).symm (t.priorBond j) = t.afterBond i := by
  have e := RealBond.at_splice (h:=h) t.frame t.bondAt n
    (by omega) j.isLt.le (t.after i) (t.before j)
  rw [bondAt,pushBond,RealBond.inverse] at e
  exact e

theorem gap_next (n : i.val+1 = j.val) (u : (t.frame 0).Response) (α : ℝ)
    (A : (t.edge j).first.Tangent) :
    pairGap (t.priorBond j) (t.localState ht q j u) α A =
      pairGap (t.afterBond i) ((t.localState ht q i u).advance (t.kernel ht q i))
        α (Frame.pullTangent (t.join i j n) A) := by
  rw [pairGap_move (t.join i j n),t.bond_next i j n,t.local_next ht q i j n]

#print axioms bond_next
#print axioms gap_next
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
