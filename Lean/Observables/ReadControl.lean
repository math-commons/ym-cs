import ReadPivot

/-!
# Uniform sampling bound independent of distances between successive energies
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.InfiniteBox.Cylinder
variable {U T K H C δ ε : ℝ} {f : ℝ → ℂ} {j d : ℕ}
variable {F : ℕ → ℝ → ℂ} {A S : Finset ℕ} {P : Finset ℝ}

def Controls (S : Finset ℕ) (F : ℕ → ℝ → ℂ) (U : ℝ) (P : Finset ℝ) :=
  P.card ≤ S.card ∧ (∀ t ∈ P, U ≤ t) ∧
    ∀ c : ℕ → ℂ, ∀ ε : ℝ, 0 ≤ ε → (∀ t ∈ P, ‖evalAt S F c t‖ ≤ ε) →
      ∀ t, U ≤ t → ‖evalAt S F c t‖ ≤ (3^S.card-1)*ε

lemma reduce_bounded {a : ℝ → ℂ} {s : ℝ} (p : Pivot U (F j) s a)
    (b : ∀ k ∈ insert j S, ∀ t, U ≤ t → ‖F k t‖ ≤ K) :
    ∀ k ∈ S, ∀ t, U ≤ t → ‖reduceAt F s a k t‖ ≤ 3*K := by
  intro k h t e
  have q := b k (mem_insert_of_mem h)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have u := mul_le_mul (p.2 t e).1 (q s p.1) (norm_nonneg _) (by norm_num)
  linarith only [u,q t e]

lemma Controls.insert_pivot {a : ℝ → ℂ} {s : ℝ} (x : j ∉ S)
    (p : Pivot U (F j) s a) (h : Controls S (reduceAt F s a) U P) :
    Controls (insert j S) F U (insert s P) := by
  refine ⟨(card_insert_le _ _).trans ?_,?_,?_⟩
  · rw [card_insert_of_notMem x]
    exact Nat.add_le_add_right h.1 _
  · intro t i
    rcases mem_insert.mp i with rfl|y
    · exact p.1
    exact h.2.1 t y
  intro c ε e b t y
  have v (T : ℝ) (q : U ≤ T) :
      ‖a T * evalAt (insert j S) F c s‖ ≤ 2*ε := by
    rw [norm_mul]
    exact mul_le_mul (p.2 T q).1 (b s (mem_insert_self ..)) (norm_nonneg _) (by norm_num)
  have w : ∀ T ∈ P, ‖evalAt S (reduceAt F s a) c T‖ ≤ 3*ε := by
    intro T i
    rw [reduce_eval x p c (h.2.1 _ i)]
    exact (norm_sub_le _ _).trans ((add_le_add (b T (mem_insert_of_mem i)) (v T (h.2.1 _ i))).trans_eq
      (by ring))
  have r := h.2.2 c _ (by positivity) w t y
  rw [reduce_eval x p c y] at r
  rw [card_insert_of_notMem x,pow_succ]
  exact (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans r)).trans
    ((add_le_add le_rfl (v t y)).trans_eq (by ring))

#print axioms reduce_bounded
#print axioms Controls.insert_pivot

end YMCS.Marked.InfiniteBox.Cylinder
