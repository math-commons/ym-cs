import ParityMarkLimit
import ParityClipLaw
import JetRefineIntegral
import JetRefineRealQuad
import ParityFlowDensity
/-!
# Physical second differences for every marked input at a recorded step

One core and one product measure work for the marks, inherited
fields and their differences, even when their row choices differ.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
open YMCS.Curvature.Block
variable {s : PairStep 1} (T : CoreForm s.E s.p.t 0)
open Bare Response
variable {a : PairStep.Inherited s} (v : Resolution a)

def coefficient (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (f : s.InputField)
    (X : Modes s.l s.M) :=
  limUnder (𝓝[>] 0) (Probe.second (s.explore T f X))

def cutLaw (s : PairStep 1) : Measure (Modes s.l s.M) :=
  Conditioned.product volume (s.p.ε/s.ε)

theorem mark_measurement (i : Fin 2) (Y : Resolution.Draw s 2) :
    v.markQuad i Y = coefficient s T (s.φ i) (BoundMarks.highClip v.P Y) := by
  rw [coefficient,form_unique T (pairCore v)]
  exact (mark_limit v i Y).limUnder_eq.symm

theorem bond_read (Y : Resolution.Draw s 1) :
    v.bondQuad Y = coefficient s T (a.field 0) (BoundMarks.highClip v.P Y) := by
  rw [coefficient,form_unique T (s.probeCore v.carry)]
  exact (bond_limit v Y).limUnder_eq.symm

theorem drop_tags (n : ℕ) (f : Modes s.l s.M → ℝ) :
    (∫ Y, f (BoundMarks.highClip v.P Y) ∂v.law n) = ∫ X, f X ∂cutLaw s := by
  rw [Resolution.law,clip_integral,gaussian,v.temp,v.width]
  rfl

theorem drop_cov (n : ℕ) (f g : Modes s.l s.M → ℝ) :
    cov (v.law n) (fun Y => f (BoundMarks.highClip v.P Y))
      (fun Y => g (BoundMarks.highClip v.P Y)) = cov (cutLaw s) f g := by
  rw [cov,cov,drop_tags v n (fun X => f X * g X),drop_tags,drop_tags]

theorem drop_third (n : ℕ) (h f g : Modes s.l s.M → ℝ) :
    third (v.law n) (fun Y => h (BoundMarks.highClip v.P Y))
      (fun Y => f (BoundMarks.highClip v.P Y)) (fun Y => g (BoundMarks.highClip v.P Y)) =
      third (cutLaw s) h f g := by
  rw [Resolution.law,clip_third,gaussian,v.temp,v.width]
  rfl

def evenPart (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (f : s.InputField)
    (X : Modes s.l s.M) := (coefficient s T f X).re
def oddPartAt (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (f : s.InputField)
    (X : Modes s.l s.M) := (coefficient s T f X).im

theorem carry_formula :
    v.carryBase.im = ∫ X, oddPartAt s T (a.field 0) X ∂cutLaw s := by
  rw [v.carry_eq,im_avg v.bond_integrable,← drop_tags v 1]
  simp only [bond_read T v,oddPartAt]

#print axioms mark_measurement
#print axioms bond_read
#print axioms drop_third
#print axioms carry_formula
end YMCS.Torus.ParityClover.Flow
end
