import PrimeEnds

/-!
# The prime exterior polynomial is the Frobenius discrepancy
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Five.Exterior.PrimeTrace
variable {R S : Type} [CommRing R] [CommRing S] {P Q : ℕ → R}
variable {m n j p k d r s : ℕ}

lemma mark_ones (n j : ℕ) : mark (fun _ => (1:R)) j (n+1) = 0 := by
  induction n generalizing j with
  | zero => simp [mark]
  | succ n ih => rw [mark,ih,ih,mul_zero,mul_zero,sub_zero]

theorem frobenius_formula [CharP R p] (h : p.Prime) (P : ℕ → R) :
    exterior P p = P 1 ^ p - P p := by
  have a := prime_ends h (fun _ => (1:R))
  rw [one_pow,one_mul] at a
  have t : exterior (fun _ => (1:R)) p = 0 := by
    obtain ⟨n,q⟩ := Nat.exists_eq_add_of_le h.two_le
    rw [q,Nat.add_comm,show n+2 = (n+1)+1 by omega,exterior_succ,mark_ones]
  have u : exterior (spike p (1:R)) p = -1 := by
    rw [t,add_comm] at a
    exact eq_neg_of_add_eq_zero_left a.symm
  rw [prime_ends h P,u,mul_neg_one,sub_eq_add_neg]

lemma mark_map (f : R →+* S) (P : ℕ → R) (n j : ℕ) :
    f (mark P j n) = mark (fun i => f (P i)) j n := by
  induction n generalizing j with
  | zero => rw [mark,mark]
  | succ n ih =>
    rw [mark,mark,map_sub,map_mul,map_mul,map_add,map_natCast,map_one,ih,ih]

lemma exterior_map (f : R →+* S) (P : ℕ → R) (n : ℕ) :
    f (exterior P n) = exterior (fun i => f (P i)) n := by
  cases n with
  | zero => exact map_one f
  | succ n => rw [exterior_succ,exterior_succ,mark_map]

#print axioms mark_ones
#print axioms frobenius_formula
#print axioms mark_map
#print axioms exterior_map

end YMCS.Five.Exterior.PrimeTrace
