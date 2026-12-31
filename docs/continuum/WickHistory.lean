import WickLaws
/-!
# The quadratic forms along an entire finite Schur history
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical Matrix
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
open YMCS.Curvature.Block.Matching Cluster
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.CloverTail
open YMCS.CloverTail.Wick (finished)
open YMCS.CloverTail.Gaussian (tri tree trilinear)
open YMCS.AnalyticHistory.Powers (Face)

variable {l : ℕ+} {τ : ℝ} {g L : ℝ}
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b n k : ℕ}

open YMCS.Curvature.Block
open PairStep PairStep.Inherited Transport
open ProbabilityTheory
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path) (ht : 0 < τ) (q : t.Readings)


theorem move_state {ι : Type} [Fintype ι] {Z : Locations 2} {z : ℝ}
    {f f' : Frame r Z z} (a : f = f') (B : f.Tangent → ι → ℝ)
    (K X Y U : Moments.Mat ι) (s : f'.Response) :
    Moments.State B K X Y U (Frame.transfer a s) ↔
      Moments.State (fun x => B (Frame.pullLinear a x)) K X Y U s := by
  subst f'
  rfl

theorem coord_retreat (i j : Fin (A.h.n+1)) (d : i.val+1 = j.val)
    (a : (t.edge j).first.Tangent) :
    A.coord t i (t.retreat i j d a) = A.coord t j a := by
  obtain ⟨x,h⟩ := t.lifts j a
  have m : i < j := Fin.lt_def.mpr (by omega)
  have e := t.back_eq i j m.le a x h
  rw [h.2 i m,t.exit_eq i j d,h.1,← t.retreat_eq i j d] at e
  rw [← e,coord_back]

def startCoord (a : (t.frame 0).Tangent) :=
  A.coord t 0 (Frame.pullLinear (t.before 0) a)

variable (K X Y : A.CurlMat t)

structure InitialForms : Prop where
  phase : Moments.Form (A.startCoord t) K (state (A.points t)).H
  left : Moments.Form (A.startCoord t) X (state (A.points t)).X
  right : Moments.Form (A.startCoord t) Y (state (A.points t)).Y

variable {K X Y} (d : A.InitialForms t K X Y)
include d

theorem at_input (j : Fin (A.h.n+1)) :
    Moments.State (A.coord t j) K X Y (A.past t ht q j.val)
      (t.localState ht q j (state (A.points t))) := by
  induction j using Fin.induction with
  | zero =>
    unfold Linked.localState
    apply (move_state _ _ _ _ _ _ _).mpr
    rw [show A.past t ht q (0 : Fin (A.h.n+1)).val = 0 by
      simp [past,YMCS.CloverTail.Wick.prior]]
    change Moments.State _ _ _ _ _ (state (A.points t))
    unfold state
    exact Moments.State.start _ _ _ d.phase d.left d.right
  | succ j ih =>
    have s := ih.advance (A.high_step t ht q j.castSucc)
    rw [← A.past_succ,← t.local_next ht q j.castSucc j.succ rfl] at s
    have a := (move_state _ _ _ _ _ _ _).mp s
    have e : (fun x => A.outcoord t j.castSucc
        (Frame.pullLinear (t.join j.castSucc j.succ rfl) x)) = A.coord t j.succ :=
      funext (A.coord_retreat t _ _ rfl)
    rw [e] at a
    exact a

theorem at_end :
    Moments.State (A.lastCoord t) K X Y (A.past t ht q (A.h.n+1))
      ((t.schur ht (t.pairCores q)).carried (state (A.points t)) (A.h.n+1)) := by
  let j := Fin.last A.h.n
  apply (move_state (t.after j) (A.outcoord t j) _ _ _ _ _).mp
  erw [(t.schur ht (t.pairCores q)).carried_next _ j,
    SchurEdge.transfer_next (t.before j) (t.after j)
      (t.schur_at ht (t.pairCores q) j).symm, A.past_succ]
  exact (A.at_input t ht q d j).advance (A.high_step t ht q j)

theorem input_integral (j : Fin (A.h.n+1)) :
    A.physicalFree t ht q j = A.physicalScale t *
      rawMoment K X Y (A.past t ht q j.val) (A.piece t ht q j.val) := by
  unfold physicalFree Linked.free Linked.standard
  rw [← (t.edge j).increment (t.pairCores q j) ht]
  exact congrArg (A.physicalScale t * ·) ((A.at_input t ht q d j).increment (A.high_step t ht q j))

theorem end_integral :
    A.terminalCoeff t ht q = A.physicalScale t *
      rawMoment K X Y (A.past t ht q (A.h.n+1)) (A.piece t ht q (A.h.n+1)) :=
  congrArg (A.physicalScale t * ·) ((A.at_end t ht q d).response (A.terminal_step t ht q))

#print axioms at_input
#print axioms at_end
#print axioms input_integral
#print axioms end_integral

end Aligned
end YMCS.Torus.ParityClover.Grid
end
