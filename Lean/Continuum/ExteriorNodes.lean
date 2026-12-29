import ExteriorList
/-! Finite signed exponential representations for Newton coefficients. The
cost bound counts terms with repetitions and requires no distinct nodes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {w : ℕ → ℝ} {s : Finset ℕ} {i m : ℕ}

def expansion (d : ℕ) (f : ℕ → ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (a z : ι → ℝ),
    Fintype.card ι ≤ d ∧ (∀ i, |z i| ≤ 1) ∧ ∀ n, f n = ∑ i, a i * z i ^ n

variable {f g : ℕ → ℝ} {d e : ℕ}

lemma expansion.sub (a : expansion d f) (b : expansion e g) :
    expansion (d+e) (fun n => f n - g n) := by
  obtain ⟨I,hI,c,x,h,u,v⟩ := a
  obtain ⟨J,hJ,k,y,q,r,s⟩ := b
  refine ⟨I ⊕ J,inferInstance,Sum.elim c (fun i => -k i),Sum.elim x y,
    by rw [Fintype.card_sum]; omega,?_,?_⟩
  · rintro (i|j)
    · exact u i
    exact r j
  intro n
  dsimp only
  rw [v,s,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,neg_mul,sum_neg_distrib,sub_eq_add_neg]

lemma expansion.mul (a : expansion d f) (b : expansion e g) :
    expansion (d*e) (fun n => f n * g n) := by
  obtain ⟨I,hI,c,x,h,u,v⟩ := a
  obtain ⟨J,hJ,k,y,q,r,s⟩ := b
  refine ⟨I × J,inferInstance,fun i => c i.1*k i.2,fun i => x i.1*y i.2,
    by rw [Fintype.card_prod]; exact Nat.mul_le_mul h q,?_,?_⟩
  · intro i
    rw [abs_mul]
    exact mul_le_one₀ (u _) (abs_nonneg _) (r _)
  intro n
  dsimp only
  rw [v,s,Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  ring

lemma expansion.div (a : expansion d f) (c : ℝ) :
    expansion d (fun n => f n / c) := by
  obtain ⟨I,hI,k,x,h,u,v⟩ := a
  refine ⟨I,hI,fun i => k i / c,x,h,u,fun n => ?_⟩
  dsimp only
  rw [v,sum_div]
  exact sum_congr rfl fun _ _ => mul_div_right_comm _ _ _

theorem expansion.bound (a : expansion d f) (he : 0 ≤ ε)
    (h : ∀ i < d, |f i| ≤ ε) (n : ℕ) : |f n| ≤ 3^n * ε := by
  obtain ⟨I,hI,k,x,l,u,v⟩ := a
  rw [v]
  refine extrapolate univ k x (fun i _ => u i) he ?_ n
  intro i hi
  rw [card_univ] at hi
  simpa only [atoms,v] using h i (hi.trans_le l)

def terms (r n : ℕ) := r * (r+1)^n

lemma newton_nodes (Q : ℕ → ℕ → ℝ) (n m : ℕ) (hm : 0 < m)
    (h : ∀ i, 0 < i → i ≤ n+m → expansion r (fun j => Q j i)) :
    expansion (terms r n) (fun j => newton (Q j) n m) := by
  induction n generalizing m with
  | zero => simpa [terms,newton] using h m hm (by omega)
  | succ n ih =>
    have u := ih 1 one_pos (fun i a _ => h i a (by omega))
    have v := ih (m+1) (by omega) (fun i a _ => h i a (by omega))
    rw [show terms r (n+1) = r*terms r n + terms r n by unfold terms; rw [pow_succ]; ring]
    exact ((h m hm (by omega)).mul (u.div (n+1:ℝ))).sub v

theorem coefficient_nodes (Q : ℕ → ℕ → ℝ)
    (h : ∀ i, 0 < i → i ≤ p+1 → expansion r (fun j => Q j i)) :
    expansion (terms r p) (fun j => coefficient (Q j) (p+1)) :=
  (newton_nodes Q p 1 one_pos h).div _ 

end Exterior
end YMCS.Five
end
