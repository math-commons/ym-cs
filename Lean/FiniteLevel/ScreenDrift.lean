import ScreenData
/-!
# A bounded family cannot gain by retaining any positive number of slice factors
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Layer
theorem remove {X : Type} (number : X → ℕ) (score : X → ℝ) {M K : ℝ}
    (bounded : ∀ x, score x ≤ M)
    (base : ∀ x, number x = 0 → score x ≤ K)
    (step : ∀ x, 0 < number x → ∃ y z, 2*score x ≤ score y + score z ∧
      number y + number z + 2 ≤ 2 * number x) : ∀ x, score x ≤ K := by
  intro x
  by_contra! h
  let ε := (score x - K) / (number x + 1 : ℝ)
  have hp : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  have jump (n : ℕ) : ∃ t, K + ε * (n + (number t:ℝ)) < score t := by
    induction n with
    | zero =>
      refine ⟨x,?_⟩
      have a : ε * (number x + 1 : ℝ) = score x - K :=
        div_mul_cancel₀ _ (by positivity)
      push_cast
      linarith
    | succ n ih =>
      obtain ⟨t,u⟩ := ih
      have g : 0 < number t := by
        by_contra! w
        have b := base t (Nat.eq_zero_of_le_zero w)
        linarith [show 0 ≤ ε * (n + (number t:ℝ)) by positivity]
      obtain ⟨y,z,a,b⟩ := step t g
      have d : (number y:ℝ) + number z + 2 ≤ 2 * number t := by exact_mod_cast b
      by_contra! q
      have v := q y
      have w := q z
      push_cast at v w
      linarith only [a,u,v,w,mul_le_mul_of_nonneg_left d hp.le]
  obtain ⟨n,r⟩ := exists_nat_gt ((M-K)/ε)
  rw [div_lt_iff₀ hp] at r
  obtain ⟨t,q⟩ := jump n
  linarith only [q,r,bounded t,show 0 ≤ ε * number t by positivity]

#print axioms remove
end Layer

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
