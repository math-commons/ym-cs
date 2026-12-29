import RateRaw

/-!
# A difference of reflected squares tested on one shorter amplitude
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Padding.PairTime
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


variable {q : ℕ}

lemma real_bound (A B : Mat I) : |(gram A B).re| ≤ ‖A‖*‖B‖ := by
  refine abs_le.mpr ⟨?_,YMCS.Marked.Padding.Tight.cs A B⟩
  have b := YMCS.Marked.Padding.Tight.cs A (-B)
  simp only [LengthChange.gram,conjTranspose_neg,Matrix.neg_mul,trace_neg,
    Complex.neg_re,norm_neg] at *
  linarith

lemma short_bound (A D : Mat I) :
    (gram (D*A) A).re ^ 2 ≤ ‖D‖^2 * (gram A A).re ^ 2 := by
  have v := (real_bound (D*A) A).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have b := pow_le_pow_left₀ (abs_nonneg _) v 2
  rwa [sq_abs,mul_assoc,← sq,mul_pow,hs A] at b

lemma delta (A B C : Mat I) (p : Bᴴ = B) (e : Cᴴ = C) (x y : ℝ) :
    (x * (gram (B*A) (B*A)).re - y * (gram (C*A) (C*A)).re)^2 ≤
    (x^2 * (gram (B*B) (B*B)).re + y^2 * (gram (C*C) (C*C)).re -
      2*x*y*(gram (B*B) (C*C)).re) * (gram A A).re^2 := by
  have b := short_bound A ((x:ℂ) • (B*B) - (y:ℂ) • (C*C))
  rw [hs_sub,norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,hs (B*B),hs (C*C)] at b
  simp only [LengthChange.gram,Matrix.sub_mul,Matrix.mul_sub,conjTranspose_mul,
    conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul,
    Complex.sub_re,Complex.star_def,Complex.conj_ofReal,Complex.re_ofReal_mul,
    Matrix.mul_assoc,p,e] at *
  convert b using 1
  ring

#print axioms real_bound
#print axioms short_bound
#print axioms delta

end YMCS.Marked.Padding.PairTime
