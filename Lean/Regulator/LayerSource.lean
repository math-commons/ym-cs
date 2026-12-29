import LayerCut
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

variable (p : Cut P) (s : star S*S = 1)
    (disjoint : ∀ r < m, r ≠ 0 → P*S^r*P = 0)

include disjoint in
lemma projected_power {j : ℕ} (a : j < m) :
    P*S^j = P*(S*(1-P))^j := by
  induction j with
  | zero => rw [pow_zero,pow_zero]
  | succ j ih =>
    rw [pow_succ (S*(1-P)),← mul_assoc,← ih (by omega),
      ← mul_assoc, mul_assoc P,← pow_succ,mul_sub,mul_one,
      disjoint _ a (by omega),sub_zero]

include p s in
lemma source_account (x : Vec N) (n : ℕ) :
    ∑ i ∈ range n, ‖act (P*(S*(1-P))^i) x‖^2 + ‖act ((S*(1-P))^n) x‖^2 =
      ‖x‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc,pow_succ' (S*(1-P)),run_mul P,run_mul (S*(1-P)),run_mul S,
      run_isometry s,p.balance,ih]

include p s disjoint in
lemma retained_source (x : Vec N) :
    ‖act (WilsonPath.collectRows P S m) x‖^2 ≤ (m:ℝ)*‖x‖^2 := by
  rw [WilsonPath.collectRows,run_sum]
  refine (WilsonPath.source (fun i => act (P*S^i) x) m).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have e : ∑ i ∈ range m, ‖act (P*S^i) x‖^2 =
      ∑ i ∈ range m, ‖act (P*(S*(1-P))^i) x‖^2 := by
    exact sum_congr rfl fun i h => by rw [projected_power disjoint (mem_range.mp h)]
  rw [e,← source_account p s x m]
  exact le_add_of_nonneg_right (sq_nonneg _)
end
end YMCS.Torus.WilsonFree.Layers
