import ParityEarlyAdvance
import ParityEarlyLift
/-!
# Transport of the signed mark along the same tangent chain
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
variable {F G : Frame r X z}


namespace Linked
variable (t : Linked r X ρ initial h) (ht : 0 < τ) (i j : Fin (h.n+1)) (a : Option (Fin 2)) (d : i ≤ j)


def oldSigned (B : (t.edge j).first.Tangent) :=
  (t.edge i).retainedMark a (t.back i j d B)

theorem old_self : t.oldSigned i i a le_rfl = (t.edge i).retainedMark a := by
  funext B
  obtain ⟨x,g⟩ := t.lifts i B
  rw [oldSigned,t.back_eq i i le_rfl B x g,g.1]

theorem old_step {o : Fin (h.n+1)} (e : i ≤ o) (n : o.val+1 = j.val) :
    t.oldSigned i j a d = fun B => t.oldSigned i o a e
      (lowLift (t.edge o).w.D (Frame.pullTangent (t.join o j n) B)) := by
  funext B
  obtain ⟨x,g⟩ := t.lifts j B
  have c : o < j := Fin.lt_def.mpr (by omega)
  have f : t.Lifts o (t.retreat o j n B) x := by
    refine ⟨?_,fun k u => g.2 k (u.trans c)⟩
    rw [g.2 _ c,t.exit_eq o j n,g.1,t.retreat_eq]
  rw [oldSigned,oldSigned,← t.retreat_eq o j n B,t.back_eq i j d B x g,t.back_eq i o e _ x f]

include ht in
theorem old_transport :
    (t.edge j).first.Faded (a.getD 0) (j.val-i.val) (t.oldSigned i j a d) := by
  induction j using Fin.induction with
  | zero =>
    have g : i = 0 := le_antisymm d (Fin.zero_le i)
    subst i
    rw [t.old_self,Nat.sub_self]
    exact (t.edge 0).retained_faded a
  | succ o ih =>
    rcases d.eq_or_lt with k|k
    · subst i
      rw [t.old_self,Nat.sub_self]
      exact (t.edge o.succ).retained_faded a
    have e : i ≤ o.castSucc := Nat.le_of_lt_succ k
    rw [t.old_step _ _ a d e rfl,
      show o.succ.val-i.val = (o.castSucc.val-i.val)+1 by
        have h₀ : i.val ≤ o.val := e
        change o.val + 1 - i.val = o.val - i.val + 1
        omega]
    exact Frame.Faded.move (t.join o.castSucc o.succ rfl) _
      ((t.edge o.castSucc).faded_next ht _ (ih e))

#print axioms old_self
#print axioms old_step
#print axioms old_transport
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
