import JetRefinePhase
/-!
# Eliminating all real subtractions from the transported sources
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

variable (i : Fin (h.n+1)) (q : t.Readings) (c : t.Expansions)

def sourceBond := t.approximate i (fun y => y.sumBond c 16)

def sourceMark (j : Fin 2) := t.approximate i (fun y =>
  y.mark j 0 + ∑ l ∈ prefixSet (h.n+1) i.val, y.moveMark c 16 j l)

theorem source_bond (U : t.Domain i) :
    (t.incomingBond i q c 16 U).im = (t.sourceBond i c U).im := by
  unfold incomingBond sourceBond approximate
  split
  · simp [Trail.deviation,Complex.im_sum,Trail.correction,ReferencePair.truncate]
  rfl

theorem source_mark (j : Fin 2) (U : t.Domain i) :
    (t.incomingMark i c 16 j U).im = (t.sourceMark i c j U).im := by
  unfold incomingMark sourceMark approximate
  split
  · simp [Trail.sumMark]
  rfl

theorem clean_bond :
    t.fromBond i q c = (q i).differenceMean.estimatedMean (t.sourceBond i c) 4 := by
  apply Probe.mean_congr
  intro Y
  apply Probe.same_second
  exact fun _ => t.source_bond i q c _

#print axioms clean_bond
#print axioms source_mark
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
