import PrimeSingle

/-!
# Reduction to the first and last entries of a power sum list in positive characteristic
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Five.Exterior.PrimeTrace
variable {R S : Type} [CommRing R] [CommRing S] {P Q : ℕ → R}
variable {m n j p k d r s : ℕ}

lemma mark_congr (a : 0 < j) (e : ∀ i, 0 < i → i ≤ n+j → P i = Q i) :
    mark P j n = mark Q j n := by
  induction n generalizing j with
  | zero => rw [mark,mark,e j a (by omega)]
  | succ n ih =>
    rw [mark,mark,e j a (by omega),ih one_pos (by
      intro i x y; exact e i x (by omega)),ih (j:=j+1) (by omega)
      (by intro i x y; exact e i x (by omega))]

lemma exterior_congr (e : ∀ i, 0 < i → i ≤ n → P i = Q i) :
    exterior P n = exterior Q n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [exterior_succ,exterior_succ]
    exact mark_congr one_pos e

def front (P : ℕ → R) (n : ℕ) := ∑ i ∈ range n, spike (i+1) (P (i+1))

lemma exterior_front (P : ℕ → R) (n : ℕ) : exterior P n = exterior (front P n) n := by
  apply exterior_congr
  intro i hi e
  unfold front
  rw [Finset.sum_apply,sum_eq_single (i-1)]
  · rw [Nat.sub_add_cancel hi]
    simp [spike]
  · intro j _ q
    simp [spike,show i ≠ j+1 by omega]
  · intro w
    exact (w (mem_range.mpr (by omega))).elim

lemma prime_front [CharP R p] (h : p.Prime) (P : ℕ → R) (a : 0 < n) (b : n < p) :
    exterior (front P n) p = P 1 ^ p := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      simp [front,exterior_one]
    rw [front,sum_range_succ,prime_add h,exterior_middle h _ (by omega) b,add_zero]
    exact ih (by omega) (by omega)

theorem prime_ends [CharP R p] (h : p.Prime) (P : ℕ → R) :
    exterior P p = P 1 ^ p + P p * exterior (spike p 1) p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne_zero
  have a : 0 < n := by have := h.one_lt; omega
  rw [exterior_front,front,sum_range_succ,prime_add h,← front,prime_front h P a (by omega)]
  congr 1
  rw [exterior_succ,exterior_succ,mark_last _ rfl]

#print axioms mark_congr
#print axioms exterior_congr
#print axioms exterior_front
#print axioms prime_front
#print axioms prime_ends

end YMCS.Five.Exterior.PrimeTrace
