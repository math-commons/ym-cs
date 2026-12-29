import CircuitCut

/-!
# The two-mode remainder is suppressed by the shorter empty gap
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
variable {m n p j N : ℕ} {x : ℝ} {f g : ℕ → ℂ}
variable {I : Type} {S : Finset I} {c : Fin m → ℂ}

variable {d k r t s a b : ℕ} {u : ℕ → ℝ} {β : ℝ}

def Controls (d : ℕ) (X : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (v : PairIndex d → ℝ) :=
  (∀ i, v i ∈ Set.Icc (0:ℝ) (F 0 0)) ∧ ∀ t s,
    F t s - part v X (t+s) s ∈ Set.Icc (0:ℝ) (F 0 0 * X d ^ s)

lemma discard (p : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) (q : Antitone u)
    (e : ¬(a < d ∧ b < d)) (t s : ℕ) : u a ^ (t+s) * u b ^ s ≤ u d ^ s := by
  have v : u a ^ t ≤ 1 := pow_le_one₀ (p a).1 (p a).2
  rw [pow_add,mul_assoc,← mul_pow]
  apply (mul_le_of_le_one_left (pow_nonneg (mul_nonneg (p a).1 (p b).1) _) v).trans
  apply pow_le_pow_left₀ (mul_nonneg (p a).1 (p b).1)
  rcases le_or_gt d a with y|y
  · exact (mul_le_of_le_one_right (p a).1 (p b).2).trans (q y)
  exact (mul_le_of_le_one_left (p b).1 (p a).2).trans (q (le_of_not_gt (fun g => e ⟨y,g⟩)))

theorem control_sum (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (v : ∀ i, 0 ≤ w i)
    (p : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) (q : Antitone u) (d : ℕ) :
    Controls d u (fun t s => ∑ i ∈ S, w i * (u i.1 ^ (t+s) * u i.2 ^ s))
      (fun i => pairMass S w i.1 i.2) := by
  constructor
  · intro i
    simpa only [Nat.add_zero,pow_zero,one_mul,mul_one] using mass_range S w v i.1 i.2
  intro t s
  simp only [Nat.add_zero,pow_zero,mul_one,part_sum,← sum_sub_distrib,sum_mul]
  constructor
  · apply sum_nonneg
    intro i _
    split
    · exact le_of_eq (sub_self _).symm
    rw [sub_zero]
    exact mul_nonneg (v _) (mul_nonneg (pow_nonneg (p _).1 _) (pow_nonneg (p _).1 _))
  apply sum_le_sum
  intro i _
  split
  · rw [sub_self]
    exact mul_nonneg (v _) (pow_nonneg (p _).1 _)
  · next e =>
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (discard p q e t s) (v _)

#print axioms discard
#print axioms control_sum

end YMCS.Marked.Corner.Circuit
