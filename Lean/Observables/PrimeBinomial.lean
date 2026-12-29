import DominanceShapes

/-!
# Binomial convolution and the shift identities for integer Newton recursion
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Five.Exterior.PrimeTrace
variable {R S : Type} [CommRing R] [CommRing S] {P Q : ℕ → R}
variable {m n j p k d r s : ℕ}

def conv (P Q : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ range (n+1), (n.choose k:R) * P k * Q (n-k)

lemma conv_zero (P Q : ℕ → R) : conv P Q 0 = P 0 * Q 0 := by simp [conv]

lemma conv_comm (P Q : ℕ → R) (n : ℕ) : conv P Q n = conv Q P n := by
  unfold conv
  rw [← Finset.sum_range_reflect]
  apply sum_congr rfl
  intro k e
  have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp e)
  rw [Nat.add_sub_cancel,Nat.choose_symm h,Nat.sub_sub_self h]
  ring

lemma conv_succ (P Q : ℕ → R) (n : ℕ) :
    conv P Q (n+1) = conv (fun k => P (k+1)) Q n + conv P (fun k => Q (k+1)) n := by
  unfold conv
  rw [Finset.sum_range_succ',Finset.sum_range_succ (n:=n) (f:=fun k =>
      (n.choose k:R)*P (k+1)*Q (n-k)),Finset.sum_range_succ' (n:=n) (f:=fun k =>
      (n.choose k:R)*P k*Q (n-k+1))]
  simp only [Nat.choose_zero_right,Nat.cast_one,Nat.sub_zero,
    Nat.choose_self,one_mul,Nat.sub_self]
  rw [Finset.sum_range_succ (n:=n)]
  simp only [Nat.choose_self,Nat.cast_one,one_mul,Nat.add_sub_add_right,Nat.sub_self]
  rw [← add_assoc (_ + _) _ (P 0 * Q (n+1)),add_right_comm _ (P _ * Q 0) (Finset.sum _ _),← Finset.sum_add_distrib]
  apply congrArg (· + P 0 * Q (n+1))
  apply congrArg (· + P (n+1) * Q 0)
  refine sum_congr rfl fun k e => ?_
  have a : n-(k+1)+1 = n-k := by have := mem_range.mp e; omega
  rw [a,Nat.choose_succ_succ,Nat.cast_add]
  ring

#print axioms conv_zero
#print axioms conv_comm
#print axioms conv_succ

end YMCS.Five.Exterior.PrimeTrace
