import JetSourceRead
import ParityPhaseRead
/-!
# Phase identity for the actual high-field chart at level one
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)

def exponent (X : Modes s.l s.M) :=
  bulk (TwoFields.input s.p.s₂ (TwoFields.corners s.l s.M) v.G) v.P
    (BoundMarks.vacuumFactor s.p.s₂ (TwoFields.corners s.l s.M)) X

def measured (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M) :=
  turn (detAt s T X) / turn (detAt s T 0)

include v in
lemma within (h : pulse S X) : X ∈ Gibbs.box (Free s.l s.M) (s.p.ε / s.ε) := by
  intro i
  rw [← v.width,← v.temp]
  simpa using (h.1 i).trans ((le_div_iff₀ v.P.tp).mpr (by simpa using v.P.td))

theorem measured_eq (bare : s.laws = Laws.start _ s.β 1) (h : pulse S X) :
    detAt s T X ≠ 0 ∧
    measured s T X = Complex.exp (2 * ((exponent v X).im:ℂ) * Complex.I) := by
  obtain ⟨n,p⟩ := v.density 0 (by simpa using s.p.room.live.le) T
  have e : packet s T X = packet s T 0 * Complex.exp (exponent v X) := by
    have a := p X (within v X h)
    simp only [Pi.zero_apply,Complex.ofReal_zero] at a
    exact a
  have w : packet s T X ≠ 0 := by rw [e]; exact mul_ne_zero n (Complex.exp_ne_zero _)
  have nonzero (z : ℂ) (r : z ≠ 0) : turn z ≠ 0 := div_ne_zero r (by simpa using r)
  constructor
  · intro dz
    have t := turn_packet T bare X w
    rw [dz,turn,turn,zero_div] at t
    exact nonzero _ w t
  rw [measured,← turn_packet T bare X w,← turn_packet T bare 0 n,e,turn_mul,
    mul_div_cancel_left₀ _ (nonzero (packet s T 0) n),turn_exp]

#print axioms measured_eq
end YMCS.Torus.ParityClover.Bare
end
