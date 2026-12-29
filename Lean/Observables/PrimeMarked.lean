import PrimeBinomial

/-!
# Expand a marked Newton recursion through a binomial convolution
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Five.Exterior.PrimeTrace
variable {R S : Type} [CommRing R] [CommRing S] {P Q : ℕ → R}
variable {m n j p k d r s : ℕ}

def mark (P : ℕ → R) (j : ℕ) : ℕ → R
  | 0 => P j
  | n+1 => P j * mark P 1 n - (n+1:R) * mark P (j+1) n

def exterior (P : ℕ → R) : ℕ → R
  | 0 => 1
  | n+1 => mark P 1 n

lemma mark_all (P : ℕ → R) (j k : ℕ) :
    mark P j k = P j * exterior P k - k * mark P (j+1) (k-1) := by
  cases k <;> simp [exterior,mark]

lemma mark_conv (P Q : ℕ → R) (j n : ℕ) :
    conv (mark P j) Q (n+1) =
      P j * conv (exterior P) Q (n+1) - (n+1:R) * conv (mark P (j+1)) Q n := by
  unfold conv
  simp only [mark_all P j,mul_sub,sub_mul,sum_sub_distrib]
  congr 1
  · rw [Finset.mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [sum_range_succ',Finset.mul_sum]
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.add_sub_add_right,
    Nat.add_sub_cancel]
  refine sum_congr rfl fun k _ => ?_
  have u : ((n+1).choose (k+1):R) * (↑(k+1:ℕ):R) = (n+1:R) * n.choose k := by
    rw [← Nat.cast_mul,← Nat.add_one_mul_choose_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [← mul_assoc,u]
  ring

lemma exterior_succ (P : ℕ → R) (n : ℕ) : exterior P (n+1) = mark P 1 n := by
  rw [exterior]

#print axioms mark_all
#print axioms mark_conv
#print axioms exterior_succ

end YMCS.Five.Exterior.PrimeTrace
