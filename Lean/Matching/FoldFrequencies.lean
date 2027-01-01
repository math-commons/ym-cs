import ParityOddLine
/-!
# Folded transverse modes and their real frequency cells
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
variable {D N n i j : ℕ}

def index (N i : ℕ) : ℤ := if 2*i < N then (i:ℤ) else (i:ℤ)-N
def freq (N i : ℕ) := lap ((index N i : ℝ) / N)

lemma fold_eq (h : 0 < N) (i : ℕ) : freq N i = Fourier.omega N i := by
  unfold freq index Fourier.omega
  split
  · simp
  push_cast
  rw [sub_div,div_self (by positivity : (N:ℝ) ≠ 0),lap,lap,mul_sub,mul_one,sin_sub_pi,neg_sq]

lemma index_bound (h : i < N) : 2 * |(index N i : ℝ)| ≤ N := by
  have v : 2 * |index N i| ≤ (N:ℤ) := by rw [abs_eq_max_neg]; unfold index; split <;> omega
  exact_mod_cast v

lemma index_inj (a : i < N) (b : j < N) (h : index N i = index N j) : i = j := by
  unfold index at h
  split at h <;> split at h <;> omega

lemma index_range (k : ℤ) (a : -(N:ℤ) ≤ 2*k) (b : 2*k < N) :
    ∃ i < N, index N i = k := by
  by_cases h : 0 ≤ k
  · exact ⟨k.toNat,by omega,by unfold index; split <;> omega⟩
  exact ⟨(k+N).toNat,by omega,by unfold index; split <;> omega⟩

lemma folded_low (h : i < N) : 16*((index N i : ℝ)/N)^2 ≤ freq N i := by
  have p : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
  have l : |(index N i : ℝ) / N| ≤ 1/2 := by
    rw [abs_div,abs_of_pos p,div_le_div_iff₀ p (by norm_num)]
    linarith [index_bound h]
  have b := lap_ge (abs_nonneg _) l
  rw [sq_abs] at b
  unfold freq
  cases le_total 0 ((index N i : ℝ)/N) with
  | inl z => rwa [abs_of_nonneg z] at b
  | inr z => simpa only [abs_of_nonpos z,lap,mul_neg,sin_neg,neg_sq] using b

lemma folded_gap (h : i < N) (a : 0 < freq N i) :
    4 ≤ (N:ℝ) * √(freq N i) := by
  have l : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
  have g : index N i ≠ 0 := by
    intro e
    simp [freq,e,lap] at a
  have u : 1 ≤ |(index N i:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |index N i| by rw [abs_eq_max_neg]; omega)
  have r := folded_low h
  field_simp at r
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt a.le]
  nlinarith [sq_abs (index N i:ℝ)]

#print axioms folded_gap

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
end
