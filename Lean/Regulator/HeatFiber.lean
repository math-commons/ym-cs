import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option autoImplicit false
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace YMCS.Conditioning
variable {I J : Type} [Fintype I] {K C δ : ℝ}

/-- One representative per close fiber. The weight of any remote
slot is large enough to pay for changing its entire triple. -/
structure Cell (I J : Type) (δ : ℝ) where
  proj : I → J
  near : I → Prop
  weight : I → ℝ
  small : 0 < δ
  floor : ∀ i, 1 ≤ weight i
  remote : ∀ i, ¬near i → 1 ≤ δ * weight i
  unique : ∀ i j, near i → near j → proj i = proj j → i = j

variable (P : Cell I J δ)

def cost (a : I → ℝ) := ∑ i, P.weight i * a i

def siblings (i j : I) := P.near i ∧ P.proj i = P.proj j ∧ i ≠ j

lemma pay_one (j : I) :
    ∑ i, (if siblings P i j then (1:ℝ) else 0) ≤ δ * P.weight j := by
  by_cases h : ∃ i, siblings P i j
  · obtain ⟨i,p,e,w⟩ := h
    rw [sum_eq_single i,if_pos (show siblings P i j from ⟨p,e,w⟩)]
    · exact P.remote j (fun g => w (P.unique i j p g e))
    · intro z _ d
      exact if_neg (fun u => d (P.unique z i u.1 p (u.2.1.trans e.symm)))
    · simp
  · have n : ∀ i, ¬siblings P i j := not_exists.mp h
    simp only [if_neg (n _),sum_const_zero]
    exact mul_nonneg P.small.le (zero_le_one.trans (P.floor _))

def other (a : I → ℝ) (i : I) :=
  ∑ j, (if siblings P i j then (1:ℝ) else 0) * a j

theorem pay (a : I → ℝ) (h : ∀ i, 0 ≤ a i) :
    ∑ i, other P a i ≤ δ * cost P a := by
  unfold other cost
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pay_one P j) (h j)

end YMCS.Conditioning
end
