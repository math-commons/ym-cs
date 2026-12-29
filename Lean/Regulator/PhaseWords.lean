import PhaseBound

set_option autoImplicit false
open Finset MeasureTheory
open scoped Classical
namespace YMCS.PeriodicCoefficient
noncomputable section
open AbsoluteComposition AbsoluteSeries Occurrence Evaluation
variable {α : Type} [Fintype α] {r B : ℝ}

def words (α : Type) [Fintype α] : ℕ → Finset (α →₀ ℕ)
  | 0 => {0}
  | d+1 => insert 0 ((univ (α := α) ×ˢ words α d).image fun z =>
    Finsupp.single z.1 1 + z.2)

lemma covers_words {ι : Type} (t : Finset ι) (f : ι → α) (d : ℕ) (h : t.card ≤ d) :
    ∑ i ∈ t, Finsupp.single (f i) 1 ∈ words α d := by
  induction d generalizing t with
  | zero =>
    have z : t = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [z,words]
  | succ d ih =>
    by_cases e : t.Nonempty
    · obtain ⟨j,hj⟩ := e
      have a := ih (t.erase j) (by rw [card_erase_of_mem hj]; omega)
      rw [words,mem_insert]
      exact Or.inr (mem_image.mpr ⟨(f j,_),mem_product.mpr ⟨mem_univ _,a⟩,
        add_sum_erase t _ hj⟩)
    simp [not_nonempty_iff_eq_empty.mp e,words]

lemma inside_words (m : α →₀ ℕ) (d : ℕ) (h : (slots m).card ≤ d) :
    m ∈ words α d := by
  have a := covers_words (slots m) (fun z => z.1) d h
  rwa [YMCS.Ward.Scalar.slots_sum] at a

lemma count_words (α : Type) [Fintype α] (d : ℕ) :
    (words α d).card ≤ (Fintype.card α + 1)^d := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [words,pow_succ]
    refine (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le _).trans ?_)
    rw [card_product,card_univ]
    have p : 1 ≤ (Fintype.card α + 1)^d := Nat.one_le_pow _ _ (by omega)
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ ih) p).trans_eq (by ring)

end
end YMCS.PeriodicCoefficient
