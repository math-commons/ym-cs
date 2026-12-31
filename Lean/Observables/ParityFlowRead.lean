import ParityWilsonUniform
import JetLawTrace
/-!
# Reading the phase of the actual restricted input law at every integration
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited Bare
open Filter
open scoped Topology
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)


def value (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M) :=
  s.laws.a (Comparison.displaced T s.ε X)

def relative (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M) :=
  Bare.turn (value s T X) / Bare.turn (value s T 0)

def angle (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M) :=
  (relative s T X).arg / 2

lemma start_value (b : s.laws = Laws.start _ s.β 1) :
    Bare.turn (value s T X) = Bare.turn (detAt s T X) := by
  unfold value
  rw [b]
  change Bare.turn ((gauge s.β _:ℂ) * _) = _
  rw [turn_mul,Bare.turn,Complex.conj_ofReal,
    div_self (Complex.ofReal_ne_zero.mpr (gauge_pos _ _).ne'),one_mul]
  simp [detAt,Torus.determinant]

theorem start_angle (b : s.laws = Laws.start _ s.β 1) :
    angle s T X = observed s T X := by
  rw [angle,relative,start_value T X b,start_value T 0 b]
  rfl

lemma cancels (n : packet s T X ≠ 0) : Bare.turn (packet s T X) = Bare.turn (value s T X) := by
  have e : ∃ r : ℝ, packet s T X = (r:ℂ) * value s T X := by
    unfold packet signedPacket ratioWeight value
    have factor (a b c d : ℝ) (z : ℂ) :
        ∃ r : ℝ, (a:ℂ) * (z * b * c * d) = r*z := by
      refine ⟨a*b*c*d,?_⟩
      push_cast
      ring
    exact factor _ _ _ _ _
  obtain ⟨r,h⟩ := e
  rw [h] at n ⊢
  exact turn_real r _ n

theorem relative_eq (h : X ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε)) :
    value s T X ≠ 0 ∧ relative s T X = Complex.exp (2 * ((exponent v X).im:ℂ) * Complex.I) := by
  obtain ⟨n,p⟩ := v.density 0 (by simpa using s.p.room.live.le) T
  have e : packet s T X = packet s T 0 * Complex.exp (exponent v X) := by
    have a := p X h
    simp only [Pi.zero_apply,Complex.ofReal_zero] at a
    exact a
  have w : packet s T X ≠ 0 := by rw [e]; exact mul_ne_zero n (Complex.exp_ne_zero _)
  have nonzero (z : ℂ) (r : z ≠ 0) : Bare.turn z ≠ 0 := div_ne_zero r (by simpa using r)
  constructor
  · intro dz
    have t := cancels T X w
    rw [dz,Bare.turn,Bare.turn,zero_div] at t
    exact nonzero _ w t
  rw [relative,← cancels T X w,← cancels T 0 n,e,turn_mul,
    mul_div_cancel_left₀ _ (nonzero (packet s T 0) n),turn_exp]

#print axioms start_angle
#print axioms relative_eq
end YMCS.Torus.ParityClover.Flow
end
