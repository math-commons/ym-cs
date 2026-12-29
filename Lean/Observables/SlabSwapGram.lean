import InfiniteCloverTheory

/-!
# A Gram determinant controls swapping two empty slabs
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open scoped Matrix.Norms.Frobenius

lemma swap_aux (U V Y : Mat I) (x : ℝ) :
    (gram (V*Y*U-U*Y*V) (V*Y*U-U*Y*V)).re ≤
    4 * ((gram V V).re - 2*x*(gram U V).re + x^2*(gram U U).re) *
      (gram U U).re * (gram Y Y).re := by
  let W := V - (x:ℂ) • U
  have h : V*Y*U-U*Y*V = W*Y*U-U*Y*W := by
    simp only [W,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul]
    abel
  have q : (gram W W).re = (gram V V).re - 2*x*(gram U V).re + x^2*(gram U U).re := by
    have e := symmetry V U
    simp only [W,LengthChange.gram,conjTranspose_sub,conjTranspose_smul,Complex.star_def,
      Complex.conj_ofReal,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul]
    unfold LengthChange.gram at e
    rw [e]
    ring
  rw [h,← q,gram_sq,gram_sq,gram_sq,gram_sq]
  have z (A B : Mat I) : ‖A*Y*B‖ ≤ ‖A‖*‖Y‖*‖B‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg B))
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add (z W U) (z U W))) 2).trans_eq ?_
  ring

theorem swap_gram (U V Y : Mat I) :
    (gram (V*Y*U-U*Y*V) (V*Y*U-U*Y*V)).re ≤
      4 * ((gram U U).re*(gram V V).re - (gram U V).re^2) * (gram Y Y).re := by
  by_cases h : U = 0
  · simp [h,LengthChange.gram]
  have p : (gram U U).re ≠ 0 := by rw [gram_sq];exact pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  refine (swap_aux U V Y ((gram U V).re/(gram U U).re)).trans_eq ?_
  field_simp
  ring

#print axioms swap_aux
#print axioms swap_gram

end YMCS.Marked.Padding
