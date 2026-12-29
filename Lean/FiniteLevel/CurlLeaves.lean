import CurlReverse
/-!
# Forward link slopes, four-face averages and centered transverse reflection
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

lemma conj_two : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]

def slope (N k : ℕ) : ℂ := phase N k - 1
def avg (N k : ℕ) : ℂ := (1 + conj (phase N k))/2
def centered (N k : ℕ) := avg N k * slope N k

lemma slope_sq (N k : ℕ) : slope N k * conj (slope N k) = (omega N k:ℂ) := by
  have h := phase_sum N k
  push_cast at h
  simp only [slope,map_sub,map_one]
  linear_combination unit N k - h

lemma avg_sq (N k : ℕ) : avg N k * conj (avg N k) = (filterAt N k:ℂ) := by
  have h := phase_sum N k
  push_cast at h
  simp [avg,filterAt,conj_two]
  linear_combination (unit N k + h) / 4

lemma centered_eq (N k : ℕ) : centered N k = (phase N k - conj (phase N k))/2 := by
  unfold centered avg slope
  linear_combination unit N k / 2

lemma centered_zero (N : ℕ) : centered N 0 = 0 := by
  simp [centered_eq,phase,Momentum.angle]

lemma centered_conj (N k : ℕ) : conj (centered N k) = -centered N k := by
  simp [centered_eq,conj_two]
  ring

lemma centered_reverse (p : 0 < N) (q : k ≤ N) : centered N (N-k) = -centered N k := by
  rw [← centered_conj,centered_eq,centered_eq,phase_reverse p q]
  simp [conj_two]

lemma four_faces (N i j : ℕ) : avg N i * avg N j =
    (1 + conj (phase N i) + conj (phase N j) + conj (phase N i * phase N j))/4 := by
  rw [avg,avg,map_mul]
  ring

#print axioms slope_sq
#print axioms avg_sq
#print axioms centered_eq
#print axioms centered_conj
#print axioms centered_reverse
#print axioms four_faces

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
