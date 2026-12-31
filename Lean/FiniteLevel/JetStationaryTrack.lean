import JetStationaryRecursion
/-!
# Exact telescoping of the real connected reference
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

variable {m : ℕ}

def source (i : Fin (h.n+1)) (x : (t.edge i).last.Point) :=
  let p := (t.edge i).w.rawPair (t.edge i).d (t.onInput i)
  p.principal ((t.edge i).last.atPoint x) - p.principal 1

lemma push_read (i : Fin (h.n+1)) (x : RealBond (t.frame i)) (u : (t.frame (i.val+1)).Point) :
    (t.pushBond i x).value u = x.value (t.lift i u) +
      t.source i (Frame.move (t.after i).symm u) := by
  let v := t.edge i
  let b := Frame.move (t.after i).symm u
  let y := RealBond.move (t.before i).symm x
  have q := v.w.bond_read v.d (t.onInput i) y (U:=v.last.atPoint b)
    ⟨b.val,b.property,rfl⟩
  have a : y.ψ (v.w.lift 1) = 0 := by
    have d := v.w.edge.center.read y.valid.2 (u₁:=0) (by simpa using p.room.live.le)
    rw [Continuation.exp_zero,center_one] at d
    exact d.trans y.zero
  have e : x.value (t.lift i u) = y.ψ (v.w.lift (v.last.atPoint b)) := by
    have z := RealBond.move_value (t.before i).symm x (v.back b)
    exact (z.symm.trans (congrArg y.ψ (v.back_read b)))
  rw [pushBond,RealBond.move_value,e]
  refine q.trans ?_
  simp only [Layer.added,a,zero_add,source]
  ring!

namespace Trail
variable {t} {m : ℕ} (y : t.Trail m)
def realSource (i : Fin (h.n+1)) := t.source i (y.point i)

def reference (j : ℕ) (hj : j ≤ h.n+1) := (t.bondAt j hj).value (y.pt j)

lemma reference_step (i : Fin (h.n+1)) (q : i.val < m) :
    y.reference (i.val+1) i.isLt = y.reference i i.isLt.le + y.realSource i := by
  rw [reference,bondAt,t.push_read,← y.steps i q]
  rfl

#print axioms push_read
#print axioms reference_step
end Trail
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
