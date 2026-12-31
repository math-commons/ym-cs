import ParityBlochJacobian
import ParityBlochGrid
/-!
# Exact half-link phases and periodic Fourier filters

The chord and the window each change sign across a full turn.
Keeping both gives identities for arbitrary representatives of the
two fermionic momenta, including wraparound at the edge of the grid.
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

def tied (p r : Triple) (k : Grid L) :=
  ∀ i, cis (r i - p i) = Fourier.phase L (pitchOf k i)

theorem move_tied (p k : Grid L) : tied (q p) (q (moveBy p k)) k := by
  intro i
  have g : Fourier.phase L (pitchOf (moveBy p k) i) =
      Fourier.phase L (pitchOf p i) * Fourier.phase L (pitchOf k i) := by
    rw [← tone_step,← tone_step,← tone_step]
    exact congrArg (fun f : Cells.Mode (cube L) => f (stepVec L i)) (move_char p k)
  apply mul_left_cancel₀ (show cis (q p i) ≠ 0 from Complex.exp_ne_zero _)
  rw [← cis_add,add_sub_cancel,cis_q,cis_q,g,mul_assoc]

lemma cis_conj (a : ℝ) : conj (cis a) = cis (-a) := by
  rw [cis_angle,cis_angle,Real.cos_neg,Real.sin_neg,map_add,map_mul,Complex.conj_ofReal,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,neg_mul,mul_neg]

lemma offset_swap (p r : Triple) (i : Axis) : offset r p i = conj (offset p r i) := by
  rw [offset,offset,cis_conj,← neg_div,neg_sub]

lemma window_swap (p r : Triple) (i : Axis) : window r p i = window p r i := by
  rw [window,window,← neg_sub (r i),neg_div,Real.cos_neg]

variable {k : Grid L} {p r : Triple}

lemma tied.square (h : tied p r k) (i : Axis) :
    Fourier.phase L (pitchOf k i) = offset p r i * offset p r i := by
  rw [← h,offset,← cis_add,add_halves]

lemma tied.avg (h : tied p r k) (i : Axis) :
    Fourier.avg L (pitchOf k i) * offset p r i = (window p r i:ℂ) := by
  have a : conj (offset p r i) * offset p r i = 1 := by rw [offset,cis_conj,cis_neg]
  rw [Fourier.avg,h.square,map_mul,div_mul_eq_mul_div,add_mul,one_mul,
    mul_assoc,a,mul_one,offset,cis_conj,cis_angle,cis_angle,Real.cos_neg,Real.sin_neg,
    Complex.ofReal_neg,window]
  ring

lemma tied.slope (h : tied p r k) (i : Axis) :
    Fourier.slope L (pitchOf k i) = Complex.I * chord p r i * offset p r i := by
  have a : conj (offset p r i) * offset p r i = 1 := by rw [offset,cis_conj,cis_neg]
  rw [Fourier.slope,h.square,← a,← sub_mul]
  congr 1
  rw [offset,cis_conj,cis_angle,cis_angle,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,chord]
  push_cast
  ring

lemma tied.centered (h : tied p r k) (i : Axis) :
    Fourier.centered L (pitchOf k i) = Complex.I * chord p r i * window p r i := by
  rw [Fourier.centered,h.slope,← h.avg]
  ring

lemma tied.omega (h : tied p r k) (i : Axis) :
    Fourier.omega L (pitchOf k i) = chord p r i * chord p r i := by
  have a : conj (offset p r i) * offset p r i = 1 := by rw [offset,cis_conj,cis_neg]
  apply Complex.ofReal_injective
  rw [← slope_sq,h.slope,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_mul]
  linear_combination -(chord p r i:ℂ)^2 * (offset p r i) * conj (offset p r i) *
    Complex.I_sq + (chord p r i:ℂ)^2 * a

theorem tied.stiff (h : tied p r k) :
    stiffness k = dot3 (chord p r) (chord p r) :=
  congrArg₂ (· + ·) (congrArg₂ (· + ·) (h.omega 0) (h.omega 1)) (h.omega 2)

#print axioms move_tied
#print axioms tied.avg
#print axioms tied.centered
#print axioms tied.stiff
end YMCS.Curvature.Block.Wilson.Bloch
end
