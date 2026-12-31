import ParityBlochChord
import ParityBlochSymbol
/-!
# The two clover rows after shifting to the midpoint of each link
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

def xLeaf (p r : Triple) : Triple :=
  ![0,-chord p r 2,chord p r 1]
def yLeaf (p r : Triple) : Triple :=
  ![chord p r 2,0,-chord p r 0]

def frame (p r : Triple) :=
  window p r 1 * window p r 2 * (window p r 0 * window p r 2)

lemma frame_swap (p r : Triple) : frame r p = frame p r := by
  simp only [frame,window_swap p r]

variable {k : Grid L} {p r : Triple}

lemma tied.xRow (h : tied p r k) (i : Axis) :
    filterRow rowX k i * offset p r i =
      Complex.I * (window p r 1 * window p r 2 * xLeaf p r i : ℝ) := by
  have a : Fourier.avg L k.2.1 * offset p r 1 = (window p r 1:ℂ) := h.avg 1
  have b : Fourier.avg L k.2.2 * offset p r 2 = (window p r 2:ℂ) := h.avg 2
  have c : Fourier.slope L k.2.1 = Complex.I * chord p r 1 * offset p r 1 := h.slope 1
  have d : Fourier.slope L k.2.2 = Complex.I * chord p r 2 * offset p r 2 := h.slope 2
  fin_cases i <;> simp [filterRow,rowX,xLeaf,c,d,← a,← b] <;> ring

lemma tied.yRow (h : tied p r k) (j : Axis) :
    filterRow rowY k j * offset p r j =
      Complex.I * (window p r 0 * window p r 2 * yLeaf p r j : ℝ) := by
  have a : Fourier.avg L k.1 * offset p r 0 = (window p r 0:ℂ) := h.avg 0
  have b : Fourier.avg L k.2.2 * offset p r 2 = (window p r 2:ℂ) := h.avg 2
  have c : Fourier.slope L k.1 = Complex.I * chord p r 0 * offset p r 0 := h.slope 0
  have d : Fourier.slope L k.2.2 = Complex.I * chord p r 2 * offset p r 2 := h.slope 2
  fin_cases j <;> simp [filterRow,rowY,yLeaf,c,d,← a,← b] <;> ring

lemma tied.shifted_pair (h : tied p r k) (i j : Axis) :
    filterRow rowX k i * conj (filterRow rowY k j) * (offset p r i * offset r p j) =
      (frame p r * xLeaf p r i * yLeaf p r j : ℝ) := by
  rw [offset_swap p r,mul_mul_mul_comm,← map_mul,h.xRow,h.yRow,map_mul,Complex.conj_I,
    Complex.conj_ofReal,frame]
  push_cast
  linear_combination -((window p r 1:ℂ) * window p r 2 * window p r 0 * window p r 2 *
    xLeaf p r i * yLeaf p r j) * Complex.I_sq

theorem tied.term (h : tied p r k) (i j : Axis) :
    tensor k i j * multiplier p r i j =
      ((2 * frame p r / stiffness k ^ 2 *
        (xLeaf p r i * yLeaf p r j * spinPair p r i j) : ℝ):ℂ) := by
  rw [tensor,multiplier,spin_trace_real,div_mul_eq_mul_div,← mul_assoc,h.shifted_pair]
  push_cast
  ring

#print axioms tied.xRow
#print axioms tied.yRow
#print axioms tied.term
end YMCS.Curvature.Block.Wilson.Bloch
end
