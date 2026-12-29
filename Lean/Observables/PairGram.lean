import PairExclusion

/-!
# Applying the same quadratic to the two arguments of the stationary Gram matrix
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate NNReal
namespace YMCS.Marked.InfiniteBox.SpectralPair

open Doubling
variable {K M : Table} {i j a b p q n l r : ℕ} {c C B μ : ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {h k : ι → ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : CommonTime.Flow E} {φ : StateWord → E} {s t : ℝ≥0} {x y : E}

variable {a₀ δ : ℝ}

variable {f : ℕ → ℝ} {v : ℕ → E}

def peak {V : Type} [AddCommGroup V] [Module ℝ V] (a : ℝ) (v : ℕ → V) (i : ℕ) :=
  (2-a^2) • v i + (2*a) • v (i+1) - v (i+1+1)

lemma gram_peak (a : ℝ) (v : ℕ → E) : Doubling.gram (peak a v) = step a (Doubling.gram v) := by
  funext i j
  simp only [Doubling.gram,peak,← Complex.coe_smul,step,act_entry,add_zero,inner_sub_right,
    inner_sub_left,inner_add_right,inner_add_left,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

lemma coordinate_peak (a : ℝ) (x : E) (v : ℕ → E) :
    Doubling.coordinate x (peak a v) = peak a (Doubling.coordinate x v) := by
  funext i
  simp only [peak,Doubling.coordinate,← Complex.coe_smul,inner_sub_right,inner_add_right,
    inner_smul_right,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,smul_eq_mul]

lemma iter_gram (a : ℝ) (v : ℕ → E) (n : ℕ) :
    (step a)^[n] (Doubling.gram v) = Doubling.gram ((peak a)^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',gram_peak,ih]

lemma iter_coordinate (a : ℝ) (x : E) (v : ℕ → E) (n : ℕ) :
    (peak a)^[n] (Doubling.coordinate x v) = Doubling.coordinate x ((peak a)^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',coordinate_peak,ih]

theorem Exclusion.estimate (h : Realized K f v x) (b : Exclusion K a₀ δ)
    (p : 0 ≤ δ) (j : δ ≤ 1) (n : ℕ) : |(peak a₀)^[n] f 0| ≤ (factor δ)^n * ‖v 0‖ := by
  have u := factor_nn p j
  rw [h.mean,iter_coordinate]
  refine (coordinate_le h.unit _ _).trans (le_of_sq_le_sq ?_ (by positivity))
  have z := b.iterate n
  rw [h.products,iter_gram,gram_self,gram_self] at z
  rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
  exact z

#print axioms gram_peak
#print axioms coordinate_peak
#print axioms iter_gram
#print axioms iter_coordinate
#print axioms Exclusion.estimate

end YMCS.Marked.InfiniteBox.SpectralPair
