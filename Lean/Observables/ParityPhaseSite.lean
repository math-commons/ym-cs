import ParityPhaseOrbit
import JetStationaryMeas
/-!
# A real-patch representative for each charged logarithm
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


namespace PairStep.Inherited.Resolution
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving TwoFields.Coarse
open YMCS.Vertices YMCS.PatchLaw YMCS.Occurrence YMCS.MeanSeries
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)
    (u : AngleSlot s.M → ℝ) (b : ‖u‖ ≤ s.p.c) (T : CoreForm s.E s.p.t u)
open YMCS.OutputRow YMCS.Ward YMCS.Ward.Link
variable [LinearOrder (Free s.l s.M)]

open Carry
variable (y : Site s.M)

def rowField (V : Field s.M) : ℂ :=
  if h : InPatch s.p V then Scalar.value (v.correctionRows y) h.choose else 0

include b in
theorem rowField_at : v.rowField y (expPoint s.p.t u) = Scalar.value (v.correctionRows y) u := by
  have h : InPatch s.p (expPoint s.p.t u) := ⟨u,b,rfl⟩
  rw [rowField,dif_pos h]
  apply v.row_turn h.choose h.choose_spec.1 b 1 _ y
  rw [h.choose_spec.2]
  funext i
  simp [Torus.rotate]

theorem rowField_orbits : OnOrbits s.p (v.rowField y) := by
  rintro _ _ ⟨x,c,rfl⟩ ⟨w,d,rfl⟩ ⟨g,e⟩
  rw [v.rowField_at x c y,v.rowField_at w d y]
  exact (v.row_turn x c d g e y).symm

theorem rowField_rated :
    Rated s.p y (v.rowField y) (phaseCost s.l s.p.ε * s.ε^2) := by
  refine ⟨0,v.correctionRows y,?_,?_⟩
  · have h := phase_rows_price v.anchor v.ok s.hl y
    rw [v.width,v.temp] at h
    exact h
  intro x c h
  dsimp only
  rw [v.rowField_at x c y,sub_zero]
  exact Scalar.read x _ h

def logField := extendPatch s.p (v.rowField y)

include b in
theorem logField_at :
    v.logField y (expPoint s.p.t u) = Scalar.value (v.correctionRows y) u :=
  (extend_on (v.rowField_orbits y) ⟨u,b,rfl⟩).trans (v.rowField_at u b y)

theorem logField_valid : Bounded (v.logField y) ∧ GaugeFixed (v.logField y) :=
  extend_valid (v.rowField_rated y) (v.rowField_orbits y)

#print axioms rowField_at
#print axioms rowField_orbits
#print axioms rowField_rated
#print axioms logField_at
#print axioms logField_valid
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
