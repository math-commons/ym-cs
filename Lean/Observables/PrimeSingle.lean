import PrimeLeibniz

/-!
# Isolate the coordinates that contribute at a prime index
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Five.Exterior.PrimeTrace
variable {R S : Type} [CommRing R] [CommRing S] {P Q : ℕ → R}
variable {m n j p k d r s : ℕ}

def spike (k : ℕ) (a : R) (i : ℕ) := if i = k then a else 0

lemma mark_support (k : ℕ) (a : R) (e : ¬ k ∣ n+j) :
    mark (spike k a) j n = 0 := by
  induction n generalizing j with
  | zero =>
    have h : j ≠ k := by intro h; apply e; simp [h]
    simp [mark,spike,h]
  | succ n ih =>
    rw [mark,ih (j:=j+1) (by rwa [show n+(j+1) = n+1+j by omega]),mul_zero,sub_zero]
    by_cases h : j = k
    · have t : ¬ k ∣ n+1 := fun t => e (dvd_add t (dvd_of_eq h.symm))
      rw [ih t,mul_zero]
    simp [spike,h]

lemma mark_one (a : R) (j n : ℕ) (e : 1 < j) : mark (spike 1 a) j n = 0 := by
  induction n generalizing j with
  | zero => simp [mark,spike,e.ne']
  | succ n ih =>
    rw [mark,ih (j+1) (by omega)]
    simp [spike,e.ne']

lemma exterior_one (a : R) (n : ℕ) : exterior (spike 1 a) n = a^n := by
  induction n with
  | zero => simp [exterior]
  | succ n ih =>
    rw [exterior_succ,mark_all,mark_one _ _ _ (by decide),ih]
    simp [spike,pow_succ']

lemma mark_last (a : R) (u : n+j=p) :
    mark (spike p a) j n = a * mark (spike p 1) j n := by
  induction n generalizing j with
  | zero =>
    have h : j = p := by omega
    simp [mark,spike,h]
  | succ n ih =>
    have h : j ≠ p := by omega
    rw [mark,mark,ih (j:=j+1) (by omega)]
    simp only [spike,if_neg h]
    ring

lemma exterior_middle (h : p.Prime) (a : R) (b : 1 < k) (c : k < p) :
    exterior (spike k a) p = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne_zero
  rw [exterior_succ]
  exact mark_support k a fun v => (Nat.dvd_prime h).mp v |>.elim b.ne' c.ne

#print axioms mark_support
#print axioms mark_one
#print axioms exterior_one
#print axioms mark_last
#print axioms exterior_middle

end YMCS.Five.Exterior.PrimeTrace
