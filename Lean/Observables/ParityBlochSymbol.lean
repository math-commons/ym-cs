import ParityBlochFilter
import ParityBlochMultiplier
/-!
# Finite regulator symbol for the physical mixed line

The external mode k and internal fermion p are averaged separately.
Two inverse Laplacians remain after the clover rows are contracted.
The factor i takes the negative imaginary part when the real Fourier
coefficient is read. All modes are retained, with the zero mode zero.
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
open YMCS.Curvature.Block.Clover

def entry (k : Grid L) (i j : Axis) :=
  weight L * ∑ p : Grid L, multiplier (q p) (q (moveBy p k)) i j

def tensor (k : Grid L) (i j : Axis) :=
  filterRow rowX k i * conj (filterRow rowY k j) / (stiffness k:ℂ)^2

def responseSymbol (k : Grid L) :=
  Complex.I * ∑ i, ∑ j, tensor k i j * entry k i j

def axialValue (f : Grid L → ℂ) (n : ℕ) :=
  (∑ k : Grid L, weight L * Fourier.phase L k.2.2 ^ n * f k).re

theorem mode_product (n : ℕ) (k : Grid L) (i j : Axis) :
    probe rowX n i k * conj (probe rowY 0 j k) =
      weight L * Fourier.phase L k.2.2 ^ n * (tensor k i j * weight L) := by
  simp only [probe,pow_zero,one_mul,map_div₀,map_mul,map_pow,Complex.conj_ofReal,
    Complex.conj_natCast]
  simp only [tensor,weight,div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

lemma fixed_transfer (n : ℕ) (k : Grid L) :
    Complex.I * (∑ p, loopTrace (profile L rowX n) (profile L rowY 0) p (moveBy p k)) =
      weight L * Fourier.phase L k.2.2 ^ n * responseSymbol k := by
  simp only [loop_expand,outgoing,returning,mode_product,responseSymbol,entry,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem line_symbol (L : ℕ+) (n : ℕ) :
    Clover.line L n 0 = axialValue (L:=L) responseSymbol n := by
  let f := loopTrace (profile L rowX n) (profile L rowY 0)
  have e : (∑ p, ∑ r, f p r) = ∑ k, ∑ p, f p (moveBy p k) := by
    rw [sum_comm (f:=fun k p => f p (moveBy p k))]
    exact sum_congr rfl fun p _ => (Equiv.sum_comp (moveBy p) (f p)).symm
  have h (z : ℂ) : -z.im = (Complex.I * z).re := by simp
  rw [line_bubble,e,h,mul_sum,axialValue]
  exact congrArg Complex.re (sum_congr rfl fun k _ => fixed_transfer n k)

theorem zero_mode (k : Grid L) (h : stiffness k = 0) : responseSymbol k = 0 := by
  simp [responseSymbol,tensor,h]

#print axioms fixed_transfer
#print axioms line_symbol
#print axioms zero_mode
end YMCS.Curvature.Block.Wilson.Bloch
end
