import CurlDot
/-!
# An exact Gaussian integral on the full finite mode space at noncontact separations
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open ProbabilityTheory
open scoped RealInnerProductSpace
variable {v w : Rows} {c d : Color} {t u : ℕ}

def axialField (N t : ℕ) := mixed (vector rowX N t) (vector rowY N t)
def pair (N n : ℕ) : ℝ :=
    (n:ℝ)^6 * ∫ z, axialField N n z * axialField N 0 z ∂stdGaussian (Noise N)

lemma orthogonal (p : 0 < N) (t u : ℕ) (c d : Color) :
    ⟪vector rowX N t c,vector rowY N u d⟫ = 0 := by
  rcases le_total u t with h|h
  · simp [inner_real h,cov_xy p]
  rw [real_inner_comm]
  simp [inner_real h,cov_yx,cov_xy p]

lemma blocks (p : 0 < N) (n : ℕ) :
    Blocks (vector rowX N n) (vector rowY N n) (vector rowX N 0) (vector rowY N 0)
      (cov rowX rowX N n).re := by
  constructor
  · intro c d
    exact ⟨orthogonal p _ _ _ _,orthogonal p _ _ _ _,orthogonal p _ _ _ _,orthogonal p _ _ _ _⟩
  · intro c d
    rw [inner_real (Nat.zero_le _),Nat.sub_zero]
  intro c d
  rw [inner_real (Nat.zero_le _),Nat.sub_zero,cov_yy]

lemma mean_zero (p : 0 < N) (n : ℕ) :
    ∫ z, axialField N n z ∂stdGaussian (Noise N) = 0 := (blocks p n).mean

lemma moment_integrable (p : 0 < N) (n : ℕ) :
    Integrable (fun z => axialField N n z * axialField N 0 z) (stdGaussian (Noise N)) :=
  (blocks p n).int

lemma real_line (a : 2 ≤ n) (b : n+2 ≤ N) :
    (n:ℝ)^3 * (cov rowX rowX N n).re = -magnitude N n := by
  have r := cov_xx a b
  rw [show (n:ℂ)^3 = (((n:ℝ)^3:ℝ):ℂ) by push_cast; rfl] at r
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.neg_re] using congrArg Complex.re r

theorem pair_eq (a : 2 ≤ n) (b : n+2 ≤ N) : pair N n = 3 * magnitude N n ^ 2 := by
  unfold pair axialField
  rw [(blocks (by omega : 0 < N) n).value]
  have h := congrArg (fun x : ℝ => 3 * x^2) (real_line a b)
  linear_combination h

theorem pair_cast (a : 2 ≤ n) (b : n+2 ≤ N) : (pair N n:ℂ) = gaussian N n := by
  rw [pair_eq a b,gaussian]

theorem pair_lower (e : N = 8*m*n) (a : 0 < m) (b : 2 ≤ n) :
    threshold ≤ pair N n := by
  have f : n+2 ≤ N := by rw [e]; nlinarith
  rw [pair_eq b f]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ positive.le (line_bound e a (by omega)) 2) (by norm_num)

#print axioms orthogonal
#print axioms blocks
#print axioms mean_zero
#print axioms moment_integrable
#print axioms pair_eq
#print axioms pair_cast
#print axioms pair_lower

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
