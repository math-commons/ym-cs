import CurlResolvent
/-!
# Filtered axial multiplier away from contact and the exceptional transverse mode
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

def screened (s : ℝ) (N n : ℕ) :=
    (∑ k ∈ range N, wave N k n * filterAt N k / (s+omega N k))/N

lemma screened_eq (v : 0 < s) (a : 0 < n) (b : n < N) :
    screened s N n = (1+s/4) * green s N n := by
  have e (k : ℕ) : wave N k n * filterAt N k / (s+omega N k) =
      (1+s/4)*(wave N k n/(s+omega N k)) - wave N k n/4 := by
    unfold filterAt
    have := den_pos v N k
    field_simp
    ring
  unfold screened
  rw [sum_congr rfl (fun k _ => e k),sum_sub_distrib,← sum_div,wave_vanish a b,
    zero_div,sub_zero,← mul_sum,mul_div_assoc]
  exact congrArg ((1+s/4) * ·) (line_eq v (a.trans b) b.le)

def diag (N i j k : ℕ) :=
    filterAt N j * filterAt N k * ((omega N j + omega N k) /
      (omega N i + omega N j + omega N k))

def fiber (N n i j : ℕ) := (∑ k ∈ range N, wave N k n * diag N i j k)/N

lemma nonzero_diag (a : 0 < omega N i + omega N j) (k n : ℕ) :
    wave N k n * diag N i j k = filterAt N j * (wave N k n * filterAt N k) -
      omega N i * filterAt N j * (wave N k n * filterAt N k /
        (omega N i + omega N j + omega N k)) := by
  have := den_pos a N k
  unfold diag
  field_simp
  ring

lemma fiber_eq (a : 2 ≤ n) (b : n+2 ≤ N) (h : 0 < omega N i + omega N j) :
    fiber N n i j = -sample N n (i,j) := by
  unfold fiber
  rw [sum_congr rfl (fun k _ => nonzero_diag h k n),sum_sub_distrib,
    ← mul_sum,contact a b,mul_zero,zero_sub,← mul_sum,neg_div,mul_div_assoc]
  change -(omega N i * filterAt N j * screened _ N n) = _
  rw [screened_eq h (by omega) (by omega)]
  unfold sample mode filterAt omega
  ring

#print axioms screened_eq
#print axioms nonzero_diag
#print axioms fiber_eq

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
