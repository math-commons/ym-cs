import CalibrationPredict

/-!
# Propagation from a finite run of values in a periodic sequence of bounded shift rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
variable {m n p j N : ℕ} {x : ℝ} {f g : ℕ → ℂ}
variable {I : Type} {S : Finset I} {c : Fin m → ℂ}

def Relation (c : Fin m → ℂ) (f : ℕ → ℂ) :=
  ∀ n : ℕ, ∑ i, c i * f (n + i.val) = 0

def Rank (m : ℕ) (f : ℕ → ℂ) :=
  ∃ c : Fin m → ℂ, ‖c‖ = 1 ∧ Relation c f

lemma coefficient_exists (a : ‖c‖ = 1) : ∃ i, c i ≠ 0 := by
  by_contra! h
  simp [show c = 0 by funext i; exact h i] at a

lemma Relation.propagate (a : Relation c f) (b : ‖c‖ = 1)
    (w : ∀ n, 0 < n → n ≤ m → f n = 0) (n : ℕ) (p : 0 < n) : f n = 0 := by
  let S := univ.filter (fun i => c i ≠ 0)
  obtain ⟨i,y⟩ := coefficient_exists b
  have r : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,y⟩⟩
  let k := S.max' r
  have g : c k ≠ 0 := (mem_filter.mp (S.max'_mem r)).2
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n m with t|t
    · exact w n p t
    have s := k.isLt
    have e := a (n-k.val)
    rw [sum_eq_single k,show n-k.val+k.val = n by omega] at e
    · exact (mul_eq_zero.mp e).resolve_left g
    · intro j _ z
      by_cases d : c j = 0
      · rw [d,zero_mul]
      have l : j ≤ k := le_max' S _ (mem_filter.mpr ⟨mem_univ _,d⟩)
      have u : j.val < k.val := show j < k from lt_of_le_of_ne l z
      rw [ih _ (by omega) (by omega),mul_zero]
    simp

theorem Rank.zero (a : Rank m f) (e : Function.Periodic f p) (b : 0 < p)
    (w : ∀ n, 0 < n → n ≤ m → f n = 0) : ∀ n, f n = 0 := by
  obtain ⟨_,v,h⟩ := a
  intro n
  rw [← e n]
  exact h.propagate v w _ (by omega)

#print axioms coefficient_exists
#print axioms Relation.propagate
#print axioms Rank.zero

end YMCS.Marked.Corner.Circuit
