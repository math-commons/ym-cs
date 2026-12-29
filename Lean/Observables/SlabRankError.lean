import SlabRankPick

/-!
# Error made by replacing a doubled slab with a multiple of a single slab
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

lemma residual (U V : Mat I) (x : ℝ) :
    ‖V - (x:ℂ) • U‖^2 = ‖V‖^2 - 2*x*(gram U V).re + x^2*‖U‖^2 := by
  rw [← gram_sq,← gram_sq,← gram_sq]
  have e := symmetry V U
  simp only [LengthChange.gram,conjTranspose_sub,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul]
  unfold LengthChange.gram at e
  rw [e];ring

lemma two_errors (U V X : Mat I) (x : ℝ) :
    ‖V*X*V - ((x:ℂ)^2) • (U*X*U)‖^2 ≤
      2 * (‖V‖^2 + x^2 * ‖U‖^2) *
      (‖V‖^2 - 2*x*(gram U V).re + x^2*‖U‖^2) * ‖X‖^2 := by
  let W := V - (x:ℂ) • U
  have h : V*X*V - ((x:ℂ)^2) • (U*X*U) = W*X*V + ((x:ℂ) • U)*X*W := by
    simp only [W,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,sq]
    abel
  have q (A B : Mat I) : ‖A*X*B‖ ≤ ‖A‖*‖X‖*‖B‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg B))
  rw [h,← residual U V x]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add (q W V) (q _ W))) 2).trans ?_
  have f : ‖(x:ℂ) • U‖^2 = x^2*‖U‖^2 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [← f]
  change _ ≤ 2 * _ * ‖W‖^2 * _
  linarith only [sq_nonneg (‖W‖*‖X‖*‖V‖ - ‖(x:ℂ) • U‖*‖X‖*‖W‖)]

lemma slack_bound (A B : Mat I) {δ : ℝ} (p : 0 < δ) :
    δ*‖B‖^2 ≤ δ*(1+δ)*‖A‖^2 + (1+δ)*‖A-B‖^2 := by
  have y : ‖B‖ ≤ ‖A‖+‖A-B‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le A (A-B)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) y 2) p.le).trans ?_
  linarith only [sq_nonneg (δ*‖A‖-‖A-B‖)]

def leakage (k δ x A B D : ℝ) :=
  k*(1+δ)*2*(D+x^2*A)*(D-2*x*B+x^2*A)

theorem small_direction (h : 0 < m) (A : Fin m → Mat I) (U V : Mat I)
    (e : V = U*U) (x : ℝ) {δ : ℝ} (p : 0 < δ) :
    ∃ z : Fin m → ℂ, ‖z‖ = 1 ∧
      (δ*(m*x^4 - (1+δ)*(‖U‖^2)^2)) * ‖U*combine A z*U‖^2 ≤
      leakage m δ x (‖U‖^2) (gram U V).re (‖V‖^2) * ‖combine A z‖^2 := by
  obtain ⟨z,q,y⟩ := unit_light h (fun i => U*A i*U) U
  rw [combine_push,← Matrix.mul_assoc U (U*combine A z),← Matrix.mul_assoc U U,Matrix.mul_assoc _ U U,← e] at y
  refine ⟨z,q,?_⟩
  let X := combine A z
  have g := slack_bound (V*X*V) (((x:ℂ)^2) • (U*X*U)) p
  rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow] at g
  unfold leakage
  change _ * ‖U*X*U‖^2 ≤ _ * ‖X‖^2
  change m*‖V*X*V‖^2 ≤ _ * ‖U*X*U‖^2 at y
  linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ δ*(1+δ)),
    mul_le_mul_of_nonneg_left (two_errors U V X x) (by positivity : 0 ≤ (m:ℝ)*(1+δ))]

#print axioms residual
#print axioms two_errors
#print axioms slack_bound
#print axioms small_direction

end YMCS.Marked.Padding
