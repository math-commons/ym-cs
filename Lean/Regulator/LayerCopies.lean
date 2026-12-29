import LayerSource
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

variable (p : Cut P) (s : star S*S = 1)
    (disjoint : ∀ r < m, r ≠ 0 → P*S^r*P = 0)

def chain (P S : Kernel N) (m : ℕ) := ∑ i ∈ range m, ((1-P)*S)^i

lemma chain_start (P S : Kernel N) (m : ℕ) :
    chain P S (m+1) = 1+(1-P)*S*chain P S m := by
  rw [chain,chain,sum_range_succ',mul_sum,pow_zero,add_comm]
  simp_rw [pow_succ']

include p s in
lemma copies (x : Vec N) (m : ℕ) :
    ‖act (chain P S m) (act P x)‖^2 ≤ m*‖act P x‖^2 := by
  induction m with
  | zero => simp [chain]
  | succ m ih =>
    rw [chain_start,run_add,run_one,run_mul,run_mul,p.split,Nat.cast_succ,add_mul,one_mul,add_comm]
    have e := p.other.contract (act S (act (chain P S m) (act P x)))
    rw [run_isometry s] at e
    exact add_le_add (le_trans (pow_le_pow_left₀ (norm_nonneg _) e _) ih) le_rfl

include p s in
lemma chain_norm (x : Vec N) (m : ℕ) : ‖act (chain P S m) x‖ ≤ m*‖x‖ := by
  induction m with
  | zero => simp [chain]
  | succ m ih =>
    rw [chain_start,run_add,run_one,run_mul,run_mul,Nat.cast_succ,add_mul,one_mul,add_comm]
    have e := p.other.contract (act S (act (chain P S m) x))
    rw [run_isometry s] at e
    exact le_trans (norm_add_le _ _) (add_le_add (e.trans ih) le_rfl)
end
end YMCS.Torus.WilsonFree.Layers
