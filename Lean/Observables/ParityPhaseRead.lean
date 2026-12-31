import ParityRealJets
/-!
# Exact doubled phase on the bare signed slice

Taking the quotient by the complex conjugate removes every real
prefactor in the packet without choosing a branch of the logarithm.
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
open YMCS.Curvature.Jet
open YMCS.Ward.Path YMCS.HighForm.Series

def turn (z : ℂ) := z / conj z

lemma turn_mul (x y : ℂ) : turn (x*y) = turn x * turn y := by
  rw [turn,turn,turn,map_mul,div_mul_div_comm]

lemma turn_exp (x : ℂ) :
    turn (Complex.exp x) = Complex.exp (2 * (x.im:ℂ) * Complex.I) := by
  rw [turn,← Complex.exp_conj,← Complex.exp_sub]
  congr 1
  apply Complex.ext <;> simp
  ring

lemma turn_real (r : ℝ) (z : ℂ) (ne : (r:ℂ)*z ≠ 0) : turn ((r:ℂ)*z) = turn z := by
  rw [turn_mul,turn,Complex.conj_ofReal,div_self (left_ne_zero_of_mul ne),one_mul]

variable {s : PairStep 1} (T : CoreForm s.E s.p.t 0)
def detAt (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M) :=
  (dirac (Comparison.displaced T s.ε X)).det

def packet (s : PairStep 1) (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M) :=
  signedPacket T s.laws.a s.ε (s.p.ε/s.ε) X

theorem turn_packet (bare : s.laws = Laws.start _ s.β 1)
    (X : Modes s.l s.M) (ne : packet s T X ≠ 0) :
    turn (packet s T X) = turn (detAt s T X) := by
  have e : ∃ r : ℝ, packet s T X = (r:ℂ)*detAt s T X := by
    unfold packet signedPacket ratioWeight detAt
    rw [bare]
    simp only [Laws.start,Torus.density,Torus.determinant,if_neg (by decide : ¬ (1:ℤ) < 0),
      Int.natAbs_one,pow_one]
    have factor (a b c d e : ℝ) (z : ℂ) :
        ∃ r : ℝ, (a:ℂ) * ((b*z) * c * d * e) = r*z := by
      refine ⟨a*b*c*d*e,?_⟩
      push_cast
      ring
    exact factor _ _ _ _ _ _
  obtain ⟨r,h⟩ := e
  rw [h] at ne ⊢
  exact turn_real r _ ne

#print axioms turn_packet
end YMCS.Torus.ParityClover.Bare
end
