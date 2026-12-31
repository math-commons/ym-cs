import ParityBlochSymbol
/-!
# The regulator discrepancy is a single axial Fourier coefficient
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

def centeredModel (k : Grid L) :=
  (SlopeSign.slope:ℂ) * Fourier.symbol Odd.variation rowY L k.1 k.2.1 k.2.2

def difference (k : Grid L) := responseSymbol k - centeredModel k

theorem centered_value (L : ℕ+) (n : ℕ) :
    axialValue (L:=L) centeredModel n = SlopeSign.slope * (cov Odd.variation rowY L n).re := by
  rw [axialValue,← Complex.re_ofReal_mul,cov,transform3,← sum_grid]
  congr 1
  rw [div_eq_mul_inv,sum_mul,mul_sum]
  simp only [Fintype.sum_prod_type,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [weight,centeredModel]
  ring

theorem difference_value (L : ℕ+) (n : ℕ) :
    axialValue (L:=L) difference n =
      Clover.line L n 0 - SlopeSign.slope * (cov Odd.variation rowY L n).re := by
  rw [line_symbol,← centered_value]
  simp only [axialValue,difference,mul_sub,sum_sub_distrib,Complex.sub_re]

#print axioms centered_value
#print axioms difference_value
end YMCS.Curvature.Block.Wilson.Bloch
end

set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open YMCS.Curvature.Block.Clover
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {g L : ℝ} (m : ℕ+) (j : ℕ)
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Curvature.Block.Wilson.Bloch

theorem response_difference (g : ℝ) :
    wilsonResponse m j g - Odd.response g (count m j) (gap j) =
      g / 4 * (gap j:ℝ)^2 * axialValue (L:=sideIndex m j) difference (gap j) := by
  rw [difference_value,wilsonResponse,Odd.response,Odd.kernel_cov (by unfold gap; omega)]
  rw [show (sideIndex m j).val = count m j from rfl]
  ring

theorem regulator_fourier (g : ℝ) :
    regulatorError m j g = 6 * maxwell m j *
      (g / 4 * (gap j:ℝ)^2 * axialValue (L:=sideIndex m j) difference (gap j)) := by
  rw [regulator_line,response_difference]

#print axioms regulator_fourier
end YMCS.Torus.ParityClover.Grid
end
