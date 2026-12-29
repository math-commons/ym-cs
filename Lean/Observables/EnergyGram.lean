import EnergyBound

/-!
# Vacuum Gram matrices transmit bounds to one-word moments
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate NNReal
namespace YMCS.Marked.InfiniteBox.Doubling

variable {K M : Table} {i j a b p q n l r : ℕ} {c C B μ : ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {h k : ι → ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : CommonTime.Flow E} {φ : StateWord → E} {s t : ℝ≥0} {x y : E}

variable {f : ℕ → ℝ} {v : ℕ → E}

def diff {V : Type} [Sub V] (v : ℕ → V) (i : ℕ) := v i - v (i+2)

def gram (v : ℕ → E) : Table := fun i j => (⟪v j,v i⟫_ℂ).re

def coordinate (x : E) (v : ℕ → E) (i : ℕ) := (⟪x,v i⟫_ℂ).re

lemma gram_diff (v : ℕ → E) : gram (diff v) = both (gram v) := by
  funext i j
  simp only [gram,diff,both,drop,add_zero,inner_sub_left,inner_sub_right,Complex.sub_re]

lemma coordinate_diff (x : E) (v : ℕ → E) :
    coordinate x (diff v) = diff (coordinate x v) := by
  funext i
  simp only [diff,coordinate,inner_sub_right,Complex.sub_re]

lemma iterate_gram (v : ℕ → E) (n : ℕ) :
    iterate (gram v) n = gram (diff^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold iterate at *
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',gram_diff,ih]

lemma iterate_coordinate (x : E) (v : ℕ → E) (n : ℕ) :
    diff^[n] (coordinate x v) = coordinate x (diff^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',coordinate_diff,ih]

lemma coordinate_le (e : ‖x‖ = 1) (v : ℕ → E) (i : ℕ) :
    |coordinate x v i| ≤ ‖v i‖ := by
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
    (by rw [e,one_mul]))

lemma gram_self (v : ℕ → E) (i : ℕ) : gram v i i = ‖v i‖^2 := by
  erw [gram,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow,Complex.ofReal_re]
  rfl

structure Realized (K : Table) (f : ℕ → ℝ) (v : ℕ → E) (x : E) : Prop where
  products : K = gram v
  mean : f = coordinate x v
  unit : ‖x‖ = 1

theorem Realized.estimate (h : Realized K f v x) (b : Admissible c K) (e : c ≤ 1)
    (n : ℕ) : |diff^[n] f 0| ≤ (1-c)^n * ‖v 0‖ := by
  have p := sub_nonneg.mpr e
  rw [h.mean,iterate_coordinate]
  refine (coordinate_le h.unit _ _).trans (le_of_sq_le_sq ?_ (by positivity))
  have z := b.powers e n
  rw [h.products,iterate_gram,gram_self,gram_self] at z
  rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
  exact z

#print axioms gram_diff
#print axioms coordinate_diff
#print axioms iterate_gram
#print axioms iterate_coordinate
#print axioms coordinate_le
#print axioms gram_self
#print axioms Realized.estimate

end YMCS.Marked.InfiniteBox.Doubling
