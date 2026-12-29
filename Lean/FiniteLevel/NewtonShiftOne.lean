import FiniteLevel
/-!
# Newton's recursion with a signed error sequence
This polynomial identity applies to arbitrary real inputs. In particular we
will add each positive eigenvalue to a signed vector of moment errors.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

variable {P Q : ℕ → ℝ} {h : ℝ} {n m : ℕ}

def includeOne (P : ℕ → ℝ) (x : ℝ) (j : ℕ) := P j + x^j

lemma n_head (P : ℕ → ℝ) (n : ℕ) :
    newton P n 1 = ((n:ℝ)+1) * coefficient P (n+1) := by
  rw [coefficient,mul_div_cancel₀ _ (by positivity)]

lemma n_next (P : ℕ → ℝ) (m n : ℕ) :
    newton P (n+1) m = P m * coefficient P (n+1) - newton P n (m+1) := by
  rw [newton,coefficient]

lemma include_newton (P : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    (coefficient (includeOne P x) (n+1) = coefficient P (n+1) + x*coefficient P n) ∧
    ∀ m, newton (includeOne P x) (n+1) m =
      newton P (n+1) m + x * newton P n m + x^m * coefficient P (n+1) := by
  induction n with
  | zero =>
    constructor
    · simp [coefficient,newton,includeOne]
    intro m
    simp only [coefficient,newton,includeOne,pow_succ,Nat.cast_zero,zero_add,div_one]
    ring
  | succ n ih =>
    have a : coefficient (includeOne P x) (n+1+1) =
        coefficient P (n+1+1) + x * coefficient P (n+1) := by
      rw [coefficient,ih.2,n_head P (n+1),n_head P n,pow_one]
      apply (div_eq_iff (by positivity)).mpr
      push_cast
      ring
    refine ⟨a,fun m => ?_⟩
    rw [n_next,a,ih.2,n_next P m (n+1),n_next P m n,includeOne,pow_succ]
    ring

theorem shifted_coefficient (P : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    coefficient (includeOne P x) (n+1) = coefficient P (n+1) + x * coefficient P n :=
  (include_newton P x n).1

lemma perturb_newton (b : 0 ≤ h) (p : 0 < m)
    (e : ∀ j, 0 < j → j ≤ n+m → |Q j| ≤ h^j) :
    |newton Q n m| ≤ ((n:ℝ)+1)*h^(n+m) := by
  induction n generalizing m with
  | zero => simpa only [newton,zero_add,Nat.cast_zero,one_mul] using e m p (by omega)
  | succ n ih =>
    have a := ih (m:=1) one_pos (fun j u v => e j u (by omega))
    have d : |coefficient Q (n+1)| ≤ h^(n+1) := by
      rw [coefficient,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1),
        div_le_iff₀ (by positivity),mul_comm]
      exact a
    have t := ih (m:=m+1) (by omega) (fun j u v => e j u (by omega))
    rw [n_next]
    refine (abs_sub _ _).trans (add_le_add (show |Q m * coefficient Q (n+1)| ≤ h^m * h^(n+1) from ?_) t |>.trans_eq ?_)
    · rw [abs_mul]
      exact mul_le_mul (e m p (by omega)) d (abs_nonneg _) (pow_nonneg b _)
    · rw [← pow_add,show m+(n+1)=n+1+m by omega,show n+(m+1)=n+1+m by omega]
      push_cast
      ring

lemma perturb_coeff (b : 0 ≤ h)
    (e : ∀ j, 0 < j → j ≤ n → |Q j| ≤ h^j) : |coefficient Q n| ≤ h^n := by
  cases n with
  | zero => simp [coefficient]
  | succ n =>
    rw [coefficient,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1),
      div_le_iff₀ (by positivity),mul_comm]
    exact perturb_newton b one_pos e

#print axioms n_head
#print axioms include_newton
#print axioms shifted_coefficient
#print axioms perturb_newton
#print axioms perturb_coeff

end FiveBox
end YMCS.Marked.FiniteLevel
