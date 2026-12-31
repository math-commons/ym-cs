import ParityDiffSummable
/-!
# Four periodic summations by parts

The Fourier increment stays fixed as N and n tend to infinity
with N = 8 m n. All constants here may depend on m.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Differences
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
open Bloch
variable {L : ℕ+}
open YMCS.Marked.FiniteLevel.FiveBox

def read (f : Grid L → ℝ) (n : ℕ) :=
  ∑ k : Grid L, Fourier.phase L k.2.2 ^ n * (f k:ℂ)

def rotor (L : ℕ+) (n : ℕ) := conj (Fourier.phase L 1 ^ n)

theorem read_translate (f : Grid L → ℝ) (n a : ℕ) :
    read (fun k => f (translate a k)) n = rotor L n ^ a * read f n := by
  unfold read
  conv_rhs => rw [← Equiv.sum_comp (translate a) (fun k =>
    Fourier.phase L k.2.2 ^ n * (f k:ℂ))]
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [translate_phase,mul_pow,← pow_mul,mul_comm a n,pow_mul]
  have h : rotor L n ^ a * (Fourier.phase L 1 ^ n) ^ a = 1 := by
    rw [← mul_pow,rotor,map_pow,← mul_pow,mul_comm (conj _),Fourier.unit,one_pow,one_pow]
  rw [← mul_assoc,← mul_assoc,mul_right_comm (rotor L n ^ a),h,one_mul]

theorem read_fourth (f : Grid L → ℝ) (n : ℕ) :
    read (fun k => fourth (fun j => f (translate j k))) n = (rotor L n - 1)^4 * read f n := by
  let S := fun j => read (fun k => f (translate j k)) n
  have e : read (fun k => fourth (fun j => f (translate j k))) n =
      S 4 - 4*S 3 + 6*S 2 - 4*S 1 + S 0 := by
    unfold S read fourth
    push_cast
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rw [translate_zero]
    ring
  rw [e]
  simp only [S,read_translate]
  ring

theorem by_parts {f : Grid L → ℝ} {C : ℝ} (c : 0 ≤ C)
    (h : ∀ k, |fourth (fun j => f (translate j k))| ≤ C * decay k) (n : ℕ) :
    ‖rotor L n - 1‖^4 * ‖read f n‖ ≤ C * (2 * series)^3 := by
  rw [← norm_pow,← norm_mul,← read_fourth,read]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (decay_sum L) c)
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [norm_mul,norm_pow,Fourier.phase,Momentum.norm,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact h k

#print axioms read_translate
#print axioms read_fourth
#print axioms by_parts
end YMCS.Curvature.Block.Wilson.Differences
end
