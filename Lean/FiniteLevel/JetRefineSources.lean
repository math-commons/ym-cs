import JetRefineResponse
/-!
# A formula involving only the earlier increments for real microscopic data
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

def RealStart := ∀ x : (t.frame 0).Point, ∀ j, ((t.frame 0).mark x j).im = 0

variable (q : t.Readings) (c : t.Expansions)

def drifts (i : Fin (h.n+1)) (j : Fin 2) := t.approximate i (fun y =>
  ∑ l ∈ prefixSet (h.n+1) i.val, y.moveMark c 16 j l)

lemma drops (e : t.RealStart) (i : Fin (h.n+1)) (j : Fin 2) (U : t.Domain i) :
    (t.sourceMark i c j U).im = (t.drifts c i j U).im := by
  unfold sourceMark drifts approximate
  split
  next b => rw [Complex.add_im,show (b.choose.mark j 0).im = 0 from e _ _,zero_add]
  rfl

def responseAt (i : Fin (h.n+1)) :=
  (q i).density + ((q i).differenceMean.estimatedMean (t.sourceBond i c) 4 +
    (q i).right.estimatedPair 0 (t.drifts c i 1) 4 +
    (q i).left.estimatedPair 1 (t.drifts c i 0) 4)

theorem response_eq (e : t.RealStart) (i : Fin (h.n+1)) :
    t.propagated q c i = t.responseAt q c i := by
  rw [propagated,responseAt]
  refine congrArg (_ + ·) (congrArg₂ (· + ·) (congrArg (_ + ·) ?_) ?_)
  · refine Probe.cross_congr _ ((q i).right.mark_integrable 0)
      ((q i).right.real_component 0 ((t.tests i).ref.real 0)) ?_
    intro Y
    apply Probe.same_second
    exact fun _ => t.drops c e i 1 _
  refine Probe.cross_congr _ ((q i).left.mark_integrable 1)
    ((q i).left.real_component 1 ((t.tests i).ref.real 1)) ?_
  intro Y
  apply Probe.same_second
  exact fun _ => t.drops c e i 0 _

lemma first_bond : t.sourceBond 0 c = fun _ => 0 := by
  funext U
  simp [sourceBond,approximate,Trail.sumBond,prefixSet]

lemma first_drift (j : Fin 2) : t.drifts c 0 j = fun _ => 0 := by
  funext U
  simp [drifts,approximate,prefixSet]

#print axioms response_eq
#print axioms first_bond
#print axioms first_drift
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
