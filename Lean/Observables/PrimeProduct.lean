import PrimeRank

/-!
# Rigidity of an array that is a finite sum of powers in both variables
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Five.Exterior.PrimeTrace
variable {R S : Type} [CommRing R] [CommRing S] {P Q : ℕ → R}
variable {m n j p k d r s : ℕ}

open scoped NNReal
variable {M N : MonoidAlgebra ℤ ℝ≥0} {a : ℕ → ℕ}
variable {A B : ℕ → Fin d → ℝ≥0} {u v : Fin d → ℝ≥0}

theorem Paired.prime (e : Paired A B) (h : p.Prime) (b : d < p) :
    elements ℤ (A p) = elements ℤ (fun i => A 1 i ^ p) := by
  haveI := char_monoid p
  have t := congrArg (reduce p) (e.vanish b)
  rw [exterior_map,frobenius_formula h,map_zero,reduce_list,reduce_list,pow_list h] at t
  exact unchanged b (sub_eq_zero.mp t).symm

lemma Paired.trade (e : Paired A B) (h : p.Prime) (b : d < p) (j : ℕ) :
    heat (B j) p = heat (fun i => A 1 i ^ j) p := by
  rw [← e,← read_elements,e.prime h b,read_elements,heat_power,heat_power,mul_comm p]

theorem Paired.product (e : Paired A B) (n j : ℕ) :
    heat (A n) j = heat (A 1) (n*j) := by
  choose a t g using fun i => Nat.exists_infinite_primes (i+d+1)
  have u : Tendsto a atTop atTop := tendsto_atTop_mono (f:=id)
    (fun i => by have := t i; change i ≤ _; omega) tendsto_id
  have b := heat_unique u (fun i => e.trade (g i) (by have := t i; omega) j)
  rw [e,b,heat_power,mul_comm j]

def extend (A : ℕ → Fin d → ℝ≥0) (n : ℕ) := if n = 0 then fun _ => 1 else A n

lemma pair_extend (e : ∀ n j, 0 < n → 0 < j → heat (A n) j = heat (B j) n) :
    Paired (extend A) (extend B) := by
  intro n j
  by_cases y : n = 0
  · subst n
    rw [heat_zero]
    simp [extend,heat]
  by_cases z : j = 0
  · subst j
    rw [heat_zero]
    simp [extend,heat]
  rw [extend,extend,if_neg y,if_neg z]
  exact e n j (Nat.pos_of_ne_zero y) (Nat.pos_of_ne_zero z)

theorem product (e : ∀ n j, 0 < n → 0 < j → heat (A n) j = heat (B j) n)
    (b : 0 < n) (j : ℕ) : heat (A n) j = heat (A 1) (n*j) := by
  simpa only [extend,if_neg b.ne',if_neg one_ne_zero] using (pair_extend e).product n j

#print axioms Paired.prime
#print axioms Paired.trade
#print axioms Paired.product
#print axioms pair_extend
#print axioms product

end YMCS.Five.Exterior.PrimeTrace
