import ExteriorList
/-! Perturbation of the exterior coefficient with explicit constants. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {w : ℕ → ℝ} {s : Finset ℕ} {i m : ℕ}

variable {P Q : ℕ → ℝ} {B : ℝ}

lemma shrink (v : ℝ) (n : ℕ) : |v / (n+1:ℝ)| ≤ |v| := by
  rw [abs_div,abs_of_pos (by positivity : 0 < (n+1:ℝ))]
  exact div_le_self (abs_nonneg _) (by simp)

lemma newton_size (hb : 0 ≤ B) (n m : ℕ) (hm : 0 < m)
    (h : ∀ i, 0 < i → i ≤ n+m → |P i| ≤ B) :
    |newton P n m| ≤ B*(2*B+2)^n := by
  induction n generalizing m with
  | zero => simpa [newton] using h m hm (by omega)
  | succ n ih =>
    have q := (shrink _ n).trans (ih 1 one_pos (fun i a _ => h i a (by omega)))
    have d := ih (m+1) (by omega) (fun i a _ => h i a (by omega))
    rw [newton]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (mul_le_mul (h m hm (by omega)) q (abs_nonneg _) hb) d).trans ?_
    rw [pow_succ]
    linarith only [show 0 ≤ (B+1)*B*(2*B+2)^n by positivity]

lemma product_error {a b c d x y : ℝ} (ha : |a| ≤ B) (hd : |d| ≤ x)
    (h : |a-c| ≤ ε) (g : |b-d| ≤ y) :
    |a*b-c*d| ≤ B*y + ε*x := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha g (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul h hd (abs_nonneg _) ((abs_nonneg _).trans h))

lemma newton_error (hb : 0 ≤ B) (n m : ℕ) (hm : 0 < m)
    (h : ∀ i, 0 < i → i ≤ n+m → |P i| ≤ B ∧ |Q i| ≤ B ∧ |P i-Q i| ≤ ε) :
    |newton P n m - newton Q n m| ≤ (2*B+2)^n * ε := by
  induction n generalizing m with
  | zero => simpa [newton] using (h m hm (by omega)).2.2
  | succ n ih =>
    have q := ih 1 one_pos (fun i a _ => h i a (by omega))
    have t := ih (m+1) (by omega) (fun i a _ => h i a (by omega))
    have u := newton_size (P := Q) hb n 1 one_pos (fun i a _ => (h i a (by omega)).2.1)
    have v : |newton P n 1 / (n+1:ℝ) - newton Q n 1 / (n+1:ℝ)| ≤ (2*B+2)^n * ε := by
      rw [← sub_div]
      exact (shrink _ _).trans q
    have b := h m hm (by omega)
    have l := product_error b.1 ((shrink _ n).trans u) b.2.2 v
    rw [newton,newton,sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add l t).trans ?_)
    rw [pow_succ]
    linarith only [mul_nonneg (show 0 ≤ (2*B+2)^n by positivity)
      ((abs_nonneg _).trans b.2.2)]

theorem coefficient_error (hb : 0 ≤ B) (n : ℕ)
    (h : ∀ i, 0 < i → i ≤ n+1 → |P i| ≤ B ∧ |Q i| ≤ B ∧ |P i-Q i| ≤ ε) :
    |coefficient P (n+1) - coefficient Q (n+1)| ≤ (2*B+2)^n * ε := by
  rw [coefficient,coefficient,← sub_div]
  exact (shrink _ _).trans (newton_error hb n 1 one_pos h)

end Exterior
end YMCS.Five
end
