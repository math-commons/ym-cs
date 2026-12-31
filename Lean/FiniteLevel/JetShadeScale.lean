import JetShadeTrace
import JetOuterScales
/-!
# Actual spacings and imaginary increments along a linked signed history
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

lemma output (i : Fin (h.n+1)) :
    (h.T i).output = (t.frame (i.val+1)).scale := by
  rw [← t.after i]
  exact (t.edge i).output (t.same i)

lemma ratio (i : Fin (h.n+1)) :
    (t.frame i).scale = (l.val:ℝ)*(t.frame (i.val+1)).scale := by
  rw [← t.before i,← t.after i]
  exact (t.edge i).ratio.symm

lemma scale (j : ℕ) (hj : j ≤ h.n+1) :
    (t.frame j).scale = (l.val:ℝ)^(h.n+1-j)*(h.T (Fin.last h.n)).output := by
  rw [t.output]
  change _ = _ * (t.frame (h.n+1)).scale
  induction hj using Nat.decreasingInduction with
  | self => simp
  | @of_succ j le ih =>
    rw [show (t.frame j).scale = _ from t.ratio ⟨j,le⟩,ih,
      show h.n+1-j = h.n+1-(j+1)+1 by omega,pow_succ',mul_assoc]

include t

theorem spacing (i : Fin (h.n+1)) :
    h.x i = z*((l.val:ℝ)^(h.n-i.val)*(h.T (Fin.last h.n)).output) := by
  rw [h.physical.spacing i,t.output i,t.scale _ i.isLt,Nat.add_sub_add_right]

theorem increment (i : Fin (h.n+1)) :
    |(h.increment i).im| ≤ r.passed*z*(h.x i^2*exp (-(r.c*h.x i))) +
      r.direct*z*(h.x i^5*exp (-(r.c*h.x i))) := by
  rw [h.physical.spacing i]
  exact (t.edge i).apply (t.same i)
    (fun y a => |(a.change+y.value).im| ≤ r.passed*z*((z*y.output)^2*exp (-(r.c*(z*y.output)))) +
      r.direct*z*((z*y.output)^5*exp (-(r.c*(z*y.output)))))
    ((t.edge i).w.odd_increment (t.edge i).d (t.edge i).odd)

#print axioms scale
#print axioms increment
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
