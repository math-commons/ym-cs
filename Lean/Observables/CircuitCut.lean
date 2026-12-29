import CircuitGrid

/-!
# Simultaneous spectral compression with two empty gaps
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
variable {m n p j N : ℕ} {x : ℝ} {f g : ℕ → ℂ}
variable {I : Type} {S : Finset I} {c : Fin m → ℂ}

variable {d k r t s a b : ℕ} {u : ℕ → ℝ} {β : ℝ}

abbrev PairIndex (d : ℕ) := Fin d × Fin d

def pairMass (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (i j : ℕ) :=
  ∑ k ∈ S, if i = k.1 ∧ j = k.2 then w k else 0

def part (v : PairIndex d → ℝ) (X : ℕ → ℝ) (a b : ℕ) :=
  ∑ k, v k * (X k.1 ^ a * X k.2 ^ b)

lemma mass_range (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (p : ∀ i, 0 ≤ w i)
    (i j : ℕ) : pairMass S w i j ∈ Set.Icc (0:ℝ) (∑ k ∈ S, w k) := by
  exact ⟨sum_nonneg fun k _ => by split <;> [exact p _;exact le_rfl],
    sum_le_sum fun k _ => by split <;> [exact le_rfl;exact p _]⟩

lemma part_sum (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (X : ℕ → ℝ) (d a b : ℕ) :
    part (fun k : PairIndex d => pairMass S w k.1 k.2) X a b =
      ∑ i ∈ S, if i.1 < d ∧ i.2 < d then w i * (X i.1 ^ a * X i.2 ^ b) else 0 := by
  simp only [part,pairMass,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  split
  · next e =>
      let j : PairIndex d := (⟨k.1,e.1⟩,⟨k.2,e.2⟩)
      rw [sum_eq_single j]
      · rw [if_pos ⟨rfl,rfl⟩]
      · intro i _ t
        rw [if_neg (fun y => t (Prod.ext (Fin.ext y.1) (Fin.ext y.2))),zero_mul]
      simp
  · next e =>
      refine sum_eq_zero fun i _ => ?_
      rw [if_neg (fun y : i.1.val = k.1 ∧ i.2.val = k.2 => e ⟨y.1 ▸ i.1.isLt,y.2 ▸ i.2.isLt⟩),zero_mul]

#print axioms mass_range
#print axioms part_sum

end YMCS.Marked.Corner.Circuit
