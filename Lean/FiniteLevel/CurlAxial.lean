import CurlKernel
/-!
# Full complex finite transform of the two transverse curl components
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

def transform3 (f : ℕ → ℕ → ℕ → ℂ) (N n : ℕ) :=
    (∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, phase N k ^ n * f i j k)/(N:ℂ)^3

def cov (v w : Rows) (N n : ℕ) :=
    transform3 (symbol v w N) N n

lemma inner_xx (p : 0 < N) (n i j : ℕ) :
    ∑ k ∈ range N, phase N k ^ n * symbol rowX rowX N i j k =
      ((∑ k ∈ range N, wave N k n * diag N i j k : ℝ):ℂ) := by
  simp only [symbol_xx]
  apply transform p
  intro k v
  simp [diag,filterAt,omega_reverse p v]

lemma cov_yy (N n : ℕ) : cov rowY rowY N n = cov rowX rowX N n := by
  simp only [cov,transform3,symbol_yy]
  rw [sum_comm]

lemma cov_yx (N n : ℕ) : cov rowY rowX N n = cov rowX rowY N n := by
  simp only [cov,transform3,symbol_yx]

theorem cov_xy (p : 0 < N) (n : ℕ) : cov rowX rowY N n = 0 := by
  unfold cov transform3
  refine (congrArg (· / (N:ℂ)^3) ?_).trans (zero_div _)
  refine sum_eq_zero fun i _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun k _ => odd_zero p _ ?_ ?_
  · simp [symbol_xy,centered_zero]
  intro j q
  rw [xy_odd p q,mul_neg]

lemma cov_diagonal (p : 0 < N) (n : ℕ) :
    (n:ℂ)^3 * cov rowX rowX N n = (diagonal N n:ℂ) := by
  unfold cov transform3 diagonal box fiber
  rw [sum_product]
  simp only [inner_xx p,← Complex.ofReal_sum,← sum_div]
  push_cast
  ring

theorem cov_xx (a : 2 ≤ n) (b : n+2 ≤ N) :
    (n:ℂ)^3 * cov rowX rowX N n = -(magnitude N n:ℂ) := by
  rw [cov_diagonal (by omega),diagonal_eq a b,Complex.ofReal_neg]

#print axioms cov_yy
#print axioms cov_yx
#print axioms cov_xy
#print axioms cov_diagonal
#print axioms cov_xx

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
