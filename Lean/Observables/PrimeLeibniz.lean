import PrimeMarked

/-!
# Integral addition law for the scaled exterior polynomial
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Five.Exterior.PrimeTrace
variable {R S : Type} [CommRing R] [CommRing S] {P Q : ℕ → R}
variable {m n j p k d r s : ℕ}

lemma shift (P Q : ℕ → R) (n : ℕ) :
    conv (exterior P) (exterior Q) (n+1) =
    conv (mark P 1) (exterior Q) n + conv (mark Q 1) (exterior P) n := by
  rw [conv_succ,conv_comm (mark Q 1)]
  simp only [exterior_succ]

lemma mark_add (P Q : ℕ → R) (j n : ℕ) :
    mark (P+Q) j n = conv (mark P j) (exterior Q) n + conv (mark Q j) (exterior P) n := by
  induction n generalizing j with
  | zero => simp [conv_zero,mark,exterior]
  | succ n ih =>
    rw [mark,ih,ih,mark_conv,mark_conv Q,conv_comm (exterior Q),shift,Pi.add_apply]
    ring

theorem exterior_add (P Q : ℕ → R) (n : ℕ) :
    exterior (P+Q) n = conv (exterior P) (exterior Q) n := by
  cases n with
  | zero => simp [conv_zero,exterior]
  | succ n => rw [exterior_succ,mark_add,shift]

lemma middle (h : p.Prime) (a : 0 < k) (b : k < p) : p ∣ p.choose k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne_zero
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  have t : n.succ ∣ n.succ.choose j.succ * j.succ := by
    rw [← Nat.add_one_mul_choose_eq]
    exact dvd_mul_right _ _
  exact (h.dvd_mul.mp t).resolve_right (Nat.not_dvd_of_pos_of_lt a b)

theorem prime_add [CharP R p] (h : p.Prime) (P Q : ℕ → R) :
    exterior (P+Q) p = exterior P p + exterior Q p := by
  rw [exterior_add,conv,sum_range_succ,sum_eq_single 0]
  · simp [exterior,add_comm]
  · intro k b a
    rw [(CharP.cast_eq_zero_iff R p _).mpr (middle h (Nat.pos_of_ne_zero a)
      (mem_range.mp b)),zero_mul,zero_mul]
  · exact fun f => (f (mem_range.mpr h.pos)).elim

#print axioms shift
#print axioms mark_add
#print axioms exterior_add
#print axioms middle
#print axioms prime_add

end YMCS.Five.Exterior.PrimeTrace
