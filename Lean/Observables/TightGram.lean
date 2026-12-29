import SelectedTests

/-!
# Compression by a nearly scalar multiple of a projection
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Padding.Tight
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Padding
variable {u v w c d : ℕ}


open scoped Matrix.Norms.Frobenius
variable {x y z : ℝ}

open Quantize (hs hs_sub empty_hermitian empty_twice)

lemma cs (A B : Mat I) : (gram A B).re ≤ ‖A‖ * ‖B‖ := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le A B) 2
  rw [sq_abs,hs_sub] at h
  linarith

lemma deviation (D V : Mat I) (x : ℝ) :
    ‖V-(x:ℂ) • D‖^2 = (gram V V).re - 2*x*(gram D V).re + x^2*(gram D D).re := by
  rw [hs_sub,hs V,hs ((x:ℂ) • D)]
  have e := symmetry V D
  simp only [LengthChange.gram,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at *
  rw [e]
  ring

lemma compress (A D : Mat I) (p : Dᴴ = D) (x : ℝ) :
    ‖D*A‖^2 ≤ (x^2+2*‖D*D-(x:ℂ) • D‖)*‖A‖^2 := by
  let B := D*D - (x:ℂ) • D
  have k : (gram A (B*A)).re = ‖D*A‖^2 - x * (gram A (D*A)).re := by
    rw [hs,symmetry A (B*A),symmetry A (D*A)]
    simp only [B,LengthChange.gram,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
      Matrix.mul_smul,conjTranspose_mul,p,Matrix.mul_assoc,trace_sub,trace_smul,smul_eq_mul,
      Complex.sub_re,Complex.re_ofReal_mul]
  have b := (cs A (B*A)).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg A))
  rw [k] at b
  have f := sq_nonneg ‖D*A-(x:ℂ) • A‖
  rw [hs_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at f
  have d : (gram (D*A) ((x:ℂ) • A)).re = x * (gram A (D*A)).re := by
    rw [symmetry]
    simp only [LengthChange.gram,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  rw [d] at f
  change _ ≤ (x^2+2*‖B‖)*‖A‖^2
  linarith

#print axioms cs
#print axioms deviation
#print axioms compress

end YMCS.Marked.Padding.Tight
