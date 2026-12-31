import ParityBlochWeight
import ParityBlochError
/-!
# Exact common centered line for the finite Wilson term and the model

The only difference is a real weight. It is the finite fermion
average of a smooth scalar in the Wilson calculation and the slope
times the three filters in the centered model.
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

def fermion (k : Grid L) : ℝ :=
  (∑ p, scalar (q p) (q (moveBy p k))) / (L:ℝ)^3

def filters (k : Grid L) : ℝ :=
  filterAt L k.1 * filterAt L k.2.1 * filterAt L k.2.2

def lineKernel (k : Grid L) := -Fourier.centered L k.2.2 / (stiffness k:ℂ)

def weighted (a : Grid L → ℝ) (n : ℕ) :=
  axialValue (fun k => lineKernel k * (a k:ℂ)) n

theorem symbol_weight (k : Grid L) :
    pairModes responseSymbol k = lineKernel k * fermion k := by
  simp only [paired_symbol,fun p => (move_tied p k).reduced_eq,← sum_div,
    ← mul_sum,weight,lineKernel,fermion]
  push_cast
  ring

theorem weight_model (k : Grid L) :
    centeredModel k = lineKernel k * ((SlopeSign.slope * filters k : ℝ):ℂ) := by
  rw [centeredModel,Odd.odd_symbol,lineKernel,filters,stiffness]
  push_cast
  ring

theorem weighted_line (L : ℕ+) (n : ℕ) :
    Clover.line L n 0 = weighted (L:=L) fermion n := by
  rw [line_symbol,← axial_pair,funext (symbol_weight (L:=L))]
  rfl

theorem weighted_kernel (L : ℕ+) {n : ℕ} (p : 0 < n) :
    Odd.kernel L n = (n:ℝ)^2 * weighted (L:=L) filters n := by
  rw [Odd.kernel_cov p,weighted,axialValue,cov,transform3,← sum_grid]
  congr 2
  simp only [Fintype.sum_prod_type,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [lineKernel,weight,Odd.odd_symbol,stiffness,filters]
  push_cast
  ring

lemma weighted_linear (a b : Grid L → ℝ) (n : ℕ) (s : ℝ) :
    weighted (fun k => a k - s * b k) n = weighted a n - s * weighted b n := by
  simp only [weighted,axialValue,← Complex.re_ofReal_mul,← Complex.sub_re,
    mul_sum,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  push_cast
  ring

theorem exact_difference (L : ℕ+) (n : ℕ) :
    axialValue (L:=L) difference n =
      weighted (L:=L) (fun k => fermion k - SlopeSign.slope * filters k) n := by
  rw [difference_value,weighted_line,weighted_linear]
  have t := centered_value L n
  rw [funext (weight_model (L:=L))] at t
  have e : SlopeSign.slope * weighted (L:=L) filters n =
      axialValue (L:=L) (fun k => lineKernel k * ((SlopeSign.slope * filters k : ℝ):ℂ)) n := by
    rw [weighted,axialValue,axialValue,← Complex.re_ofReal_mul,mul_sum]
    congr 1
    apply sum_congr rfl
    intro k _
    push_cast
    ring
  rw [e,t]

#print axioms symbol_weight
#print axioms weighted_line
#print axioms weighted_kernel
#print axioms exact_difference
end YMCS.Curvature.Block.Wilson.Bloch
end
