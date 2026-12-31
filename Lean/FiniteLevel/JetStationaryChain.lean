import JetStationaryNext
/-!
# The real microscopic observable transported solely by stationary lifts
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
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History k P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

def startRef : Reference (t.frame 0) :=
  Reference.start _ (by
    have b : (t.edge 0).first = t.frame 0 := t.before 0
    rw [← b]
    exact (t.edge 0).odd)

def pushRef (i : Fin (h.n+1)) (x : Reference (t.frame i)) :
    Reference (t.frame (i.val+1)) :=
  Reference.move (t.after i)
    ((t.edge i).w.nextReference _ _ (Reference.move (t.before i).symm x) (t.edge i).exactStep)

lemma push_value (i : Fin (h.n+1)) (x : Reference (t.frame i))
    (u : (t.frame (i.val+1)).Point) (j : Fin 2) :
    (t.pushRef i x).value u j = x.value (t.lift i u) j := by
  let b := Frame.move (t.after i).symm u
  let y := Reference.move (t.before i).symm x
  have q : (t.edge i).w.reference _ y j ((t.edge i).last.atPoint b) =
      y.value ((t.edge i).back b) j := by
    refine (extend_on ((t.edge i).w.compatible _ y j) (U:=(t.edge i).last.atPoint b)
      ⟨b.val,b.property,rfl⟩).trans ?_
    exact congrArg (y.φ j) ((t.edge i).back_read b).symm
  rw [pushRef,Reference.move_value]
  refine q.trans ?_
  unfold y
  rw [Reference.move_value]
  rfl

def refAt : (m : ℕ) → m ≤ h.n+1 → Reference (t.frame m)
  | 0, _ => t.startRef
  | m+1, hm => t.pushRef ⟨m,hm⟩ (refAt m (Nat.le_of_succ_le hm))

def onInput (i : Fin (h.n+1)) : Reference (t.edge i).first :=
  Reference.move (t.before i).symm (t.refAt i i.isLt.le)

#print axioms push_value
#print axioms refAt
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
