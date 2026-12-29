import CurlStep
/-!
# Finite Fourier inversion for the periodic one-dimensional response
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

def line (s : ℝ) (N n : ℕ) := (∑ k ∈ range N, wave N k n / (s + omega N k))/N

lemma den_pos (v : 0 < s) (N k : ℕ) : 0 < s+omega N k :=
  add_pos_of_pos_of_nonneg v (omega_nn N k)

lemma line_jump (v : 0 < s) (p : 0 < N) :
    (2+s)*line s N 0 - line s N 1 - line s N (N-1) = 1 := by
  have e (k : ℕ) :
      (2+s)*(wave N k 0 / (s+omega N k)) - wave N k 1 / (s+omega N k)
        - wave N k (N-1)/(s+omega N k) = 1 := by
    rw [wave_last p,wave_zero,wave_one,← mul_div_assoc,← sub_div,← sub_div]
    apply (div_eq_iff (den_pos v N k).ne').mpr
    ring
  unfold line
  rw [← mul_div_assoc,← sub_div,← sub_div,mul_sum,← sum_sub_distrib,← sum_sub_distrib,
    sum_congr rfl (fun k _ => e k)]
  simp [div_self (show (N:ℝ) ≠ 0 by positivity)]

lemma line_next (v : 0 < s) (q : j+2 ≤ N) :
    (2+s)*line s N (j+1) = line s N j + line s N (j+2) := by
  have e (k : ℕ) :
      (2+s)*(wave N k (j+1)/(s+omega N k)) =
        wave N k j/(s+omega N k) + wave N k (j+2)/(s+omega N k) + wave N k (j+1) := by
    rw [← mul_div_assoc,← add_div,div_eq_iff (den_pos v N k).ne',add_mul _ (wave N k (j+1)),
      div_mul_cancel₀ _ (den_pos v N k).ne']
    linarith only [wave_step N k j]
  unfold line
  rw [← mul_div_assoc,mul_sum,sum_congr rfl (fun k _ => e k),sum_add_distrib,
    wave_vanish (Nat.succ_pos j) (by omega),add_zero,sum_add_distrib,add_div]

lemma line_solves (v : 0 < s) (p : 0 < N) : Response s N (line s N) := by
  refine ⟨?_,line_jump v p,fun _ => line_next v⟩
  simp only [line,wave_end p,wave_zero]

lemma line_eq (v : 0 < s) (p : 0 < N) (q : n ≤ N) : line s N n = green s N n :=
  Response.unique v p (line_solves v p) n q

#print axioms line_jump
#print axioms line_next
#print axioms line_solves
#print axioms line_eq

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
