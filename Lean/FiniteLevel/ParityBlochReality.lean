import ParityBlochGrid
/-!
# Reality of the two Fourier profiles on links
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Bloch
open YMCS.Torus YMCS.Terminal.Band
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier hiding Color
variable {L : ℕ+}

lemma phase_opposite (k : Grid L) (i : Axis) :
    Fourier.phase L (pitchOf (opposite L k) i) = conj (Fourier.phase L (pitchOf k i)) := by
  rw [← tone_step,← tone_step]
  exact opposite_eval k (stepVec L i)

lemma omega_opposite (k : Grid L) (i : Axis) :
    omega L (pitchOf (opposite L k) i) = omega L (pitchOf k i) := by
  have e := congrArg Complex.re (phase_opposite k i)
  rw [Complex.conj_re,phase_re,phase_re] at e
  linarith

theorem stiff_opposite (k : Grid L) : stiffness (opposite L k) = stiffness k :=
  congrArg₂ (· + ·) (congrArg₂ (· + ·) (omega_opposite k 0) (omega_opposite k 1))
    (omega_opposite k 2)

def filterRow (v : Rows) (k : Grid L) : Row := v L k.1 k.2.1 k.2.2

def realRow (v : Rows) := ∀ {L : ℕ+} (k : Grid L) (i : Axis),
    filterRow v (opposite L k) i = conj (filterRow v k i)

theorem real_X : realRow rowX := by
  intro L k i
  have a : Fourier.phase L (opposite L k).2.1 = conj (Fourier.phase L k.2.1) := phase_opposite k 1
  have b : Fourier.phase L (opposite L k).2.2 = conj (Fourier.phase L k.2.2) := phase_opposite k 2
  fin_cases i <;> simp [filterRow,rowX,avg,Fourier.slope,a,b,conj_two]

theorem real_Y : realRow rowY := by
  intro L k i
  have a : Fourier.phase L (opposite L k).1 = conj (Fourier.phase L k.1) := phase_opposite k 0
  have b : Fourier.phase L (opposite L k).2.2 = conj (Fourier.phase L k.2.2) := phase_opposite k 2
  fin_cases i <;> simp [filterRow,rowY,avg,Fourier.slope,a,b,conj_two]

def probe (v : Rows) (n : ℕ) (i : Axis) (k : Grid L) :=
  Fourier.phase L k.2.2 ^ n * filterRow v k i / ((L:ℂ)^3 * (stiffness k:ℂ))

lemma probe_opposite {v : Rows} (h : realRow v) (n : ℕ) (i : Axis) (k : Grid L) :
    probe v n i (opposite L k) = conj (probe v n i k) := by
  have b : Fourier.phase L (opposite L k).2.2 = conj (Fourier.phase L k.2.2) := phase_opposite k 2
  rw [probe,probe,b,h,stiff_opposite,map_div₀,map_mul,map_pow,map_mul,map_pow,
    Complex.conj_ofReal,Complex.conj_natCast]

theorem real_probe {v : Rows} (h : realRow v) (n : ℕ) (i : Axis) (x : Point L) :
    ((synthesize (probe v n i) x).re:ℂ) = synthesize (probe v n i) x := by
  have m : conj (synthesize (probe v n i) x) = synthesize (probe v n i) x := by
    conv_rhs => rw [synthesize,← Equiv.sum_comp (opposite L) (fun k => charOf k (-x) * probe v n i k)]
    simp only [synthesize,map_sum,map_mul,opposite_eval,probe_opposite h]
  rw [Complex.re_eq_add_conj,m]
  ring

#print axioms real_X
#print axioms real_Y
#print axioms real_probe
end YMCS.Curvature.Block.Wilson.Bloch
end
