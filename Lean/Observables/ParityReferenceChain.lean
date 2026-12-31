import ParityReferenceLead
import ParityJointSteps
/-!
# Simultaneous matching of both real reference marks at every frame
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

structure Paired {f : Frame r X z} (a : Reference f) (u : f.Response) (α : ℝ) : Prop where
  left : ReferenceLead (a.φ 0) u.X α
  right : ReferenceLead (a.φ 1) u.Y α

namespace Paired
variable {f g f' g' : Frame r X z}

theorem transfer (e : f = g) {a : Reference g} {u : g.Response} (d : Paired a u α) :
    Paired (Reference.move e.symm a) (Frame.transfer e u) α := by
  subst g
  exact d

theorem advance {K : SchurEdge f g} {K' : SchurEdge f' g'}
    (s : f = f') (t : g = g') (e : HEq K K') {u : f'.Response} {b : Reference g}
    (d : Paired b ((Frame.transfer s u).advance K.K) α) :
    Paired (Reference.move t b) (u.advance K'.K) α := by
  subst f' g'
  cases eq_of_heq e
  exact d

theorem step (v : Passage r X z ρ) (ht : 0 < τ) (T : v.Core) {a : Reference v.first}
    {u : v.first.Response} (d : Paired a u α) :
    Paired (v.w.nextReference v.d v.e a v.exactStep)
      (u.advance (v.edgeOf ht (v.form T)).K) α :=
  ⟨v.push_lead a 0 T ht u.x d.left,v.push_lead a 1 T ht u.y d.right⟩
end Paired

namespace Linked
variable (t : Linked r X ρ initial h) (ht : 0 < τ) (T : t.Cores)
    {u : (t.frame 0).Response} (d : Paired t.startRef u α)
include d

theorem paired_at (j : ℕ) (hj : j ≤ h.n+1) :
    Paired (t.refAt j hj) ((t.schur ht T).carried u j) α := by
  induction j with
  | zero => rw [refAt,SchurPath.carried]; exact d
  | succ j ih =>
    let i : Fin (h.n+1) := ⟨j,hj⟩
    rw [refAt,show (t.schur ht T).carried u (j+1) = _ from
      (t.schur ht T).carried_next u i]
    exact Paired.advance (t.before i) (t.after i) (t.schur_at ht T i).symm
      (Paired.step (t.edge i) ht (T i) (Paired.transfer (t.before i) (ih (by omega))))

theorem paired_input (q : t.Readings) (i : Fin (h.n+1)) :
    Paired (t.onInput i) (t.localState ht q i u) α :=
  Paired.transfer (t.before i) (t.paired_at ht (t.pairCores q) d i i.isLt.le)

#print axioms Paired.step
#print axioms paired_at
#print axioms paired_input
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
