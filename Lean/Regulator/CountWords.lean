import Monomials
import ListRow

/-!
Count all owner words from a finite family (possibly only part of one
word length) by their image in the list sum. The alphabet, the set
of owners and the depth bound are chosen after the finite family.
-/

namespace YMCS.CountWords
open Finset OrderedExp ListRow
noncomputable section

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]

def letters (k : ι × Word α) : List α := List.ofFn k.2.2

omit [DecidableEq ι] [DecidableEq α] in
lemma pair_inj : Function.Injective (fun k : ι × Word α => (k.1, letters k)) := by
  rintro ⟨i,n,u⟩ ⟨j,m,v⟩ eq
  simp only [Prod.mk.injEq,letters] at eq
  obtain ⟨rfl,h⟩ := eq
  have hn := congrArg List.length h
  simp only [List.length_ofFn] at hn
  have e : n = m := Nat.succ.inj hn
  subst m
  rw [List.ofFn_injective h]

omit [DecidableEq ι] [DecidableEq α] in
lemma mass_eq (v : α → ℝ) (k : ι × Word α) :
    mass v (letters k) = ∏ j, v (k.2.2 j) := by
  simp only [mass, letters, List.map_ofFn, List.prod_ofFn, Function.comp_apply]

def ok (S : α → Finset ι) (x : ι) (k : ι × Word α) : Prop :=
  (∀ a ∈ letters k, k.1 ∈ S a) ∧ hits S x (letters k)

instance (S : α → Finset ι) (x : ι) (k : ι × Word α) : Decidable (ok S x k) := by
  unfold ok
  infer_instance

def selected (O : Finset ι) (F : Finset α) (S : α → Finset ι) (x : ι) (n : ℕ) :=
  O.biUnion fun e =>
    ((words (F.filter (fun a => e ∈ S a)) n).filter (hits S x)).image (Prod.mk e)

lemma selected_sum (O : Finset ι) (F : Finset α) (S : α → Finset ι) (x : ι)
    (v : α → ℝ) (n : ℕ) :
    ∑ p ∈ selected O F S x n, mass v p.2 = total O F S x v n := by
  unfold selected total hitSum
  rw [sum_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_image (by exact fun _ _ _ _ h => (Prod.mk.inj h).2), sum_filter]
  · intro i _ j _ ne
    apply disjoint_left.mpr
    intro z hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,hb⟩ := mem_image.mp hj
    exact ne (Prod.mk.inj hb).1.symm

lemma fixed (L : Finset (ι × Word α)) (S : α → Finset ι) (x : ι) (n : ℕ)
    {v : α → ℝ} (hv : ∀ a, 0 ≤ v a)
    {O : Finset ι} {F : Finset α}
    (h : ∀ k ∈ L, k.1 ∈ O ∧ (∀ a ∈ letters k, a ∈ F)) :
    ∑ k ∈ L with k.2.1 = n ∧ ok S x k, mass v (letters k) ≤ total O F S x v (n+1) := by
  let L' := L.filter (fun k => k.2.1 = n ∧ ok S x k)
  let I (k : ι × Word α) := (k.1,letters k)
  have sub : L'.image I ⊆ selected O F S x (n+1) := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨hl,hn,hk',hh⟩ := mem_filter.mp hk
    obtain ⟨ho,hf⟩ := h k hl
    refine mem_biUnion.mpr ⟨k.1,ho,mem_image.mpr ⟨letters k,mem_filter.mpr ⟨?_,hh⟩,rfl⟩⟩
    rw [mem_words]
    exact ⟨by simp [letters,hn],fun a ha => mem_filter.mpr ⟨hf a ha,hk' a ha⟩⟩
  rw [← selected_sum]
  refine le_trans (b := ∑ p ∈ L'.image I, mass v p.2) ?_
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => mass_nonneg hv _))
  rw [sum_image pair_inj.injOn]

lemma dominate (L : Finset (ι × Word α)) (S : α → Finset ι) (x : ι)
    {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) {C : ℝ} (hc : 0 ≤ C)
    (rows : ∀ F : Finset α, ∀ e, (∑ a ∈ F with e ∈ S a, v a) ≤ C)
    (root : ∀ F : Finset α, (∑ a ∈ F with x ∈ S a, ((S a).card : ℝ)*v a) ≤ C)
    (cost : (ι × Word α) → ℝ) (price : ℕ → ℝ) (hn : ∀ n, 0 ≤ price n)
    (hs : ∀ k ∈ L, ok S x k → cost k ≤ mass v (letters k) * price k.2.1)
    (hz : ∀ k ∈ L, ¬ok S x k → cost k = 0)
    {K : ℝ} (sum : ∀ m, (∑ n ∈ range m, (n+1 : ℝ) * C^(n+1) * price n) ≤ K) :
    ∑ k ∈ L, cost k ≤ K := by
  let O := L.image Prod.fst
  let F := L.biUnion (fun k => (letters k).toFinset)
  have cover (k) (hk : k ∈ L) : k.1 ∈ O ∧ (∀ a ∈ letters k, a ∈ F) :=
    ⟨mem_image_of_mem _ hk, fun a ha => mem_biUnion.mpr
      ⟨k,hk,List.mem_toFinset.mpr ha⟩⟩
  let idx (k : ι × Word α) := k.2.1
  let m := L.sup idx + 1
  have index (k) (hk : k ∈ L) : idx k ∈ range m :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup hk))
  rw [← sum_fiberwise_of_maps_to index cost]
  refine le_trans (b := ∑ n ∈ range m, (n+1 : ℝ)*C^(n+1)*price n) ?_ (sum m)
  refine sum_le_sum fun n _ => ?_
  have h := (fixed L S x n hv cover).trans
    (owner_count O F S x hv hc (fun e _ => rows F e) (root F) n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (hn n))
  conv_rhs => rw [sum_mul, ← filter_filter, sum_filter]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨hL,hn⟩ := mem_filter.mp hk
  split
  · next h' => exact (hs k hL h').trans_eq (by rw [show k.2.1 = n from hn])
  · next h' => exact (hz k hL h').le

def price (u z q : ℝ) : ℕ → ℝ
  | 0 => u*q^3 + u^2*q^4
  | n+1 => u^2*q^6 * (z*q^2)^n / ((n+2).factorial : ℝ)

def totalPrice (C u z q : ℝ) :=
  C*u*q^3 + C*u^2*q^4 + (C*u)^2*q^6*Real.exp (C*z*q^2)

lemma price_nn {u z q : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) (hq : 0 ≤ q) (n : ℕ) :
    0 ≤ price u z q n := by
  cases n <;> simp only [price] <;> positivity

theorem sum_price {C u z q : ℝ} (hc : 0 ≤ C) (hu : 0 ≤ u)
    (hz : 0 ≤ z) (hq : 0 ≤ q) (m : ℕ) :
    (∑ n ∈ range m, (n+1 : ℝ) * C^(n+1) * price u z q n) ≤ totalPrice C u z q := by
  let f (n : ℕ) := (n : ℝ)*C^n
  have hh := sum_long (f := f) hc (z := z*q^2) (by positivity)
    (by intro n; simp [f])
  cases m with
  | zero => rw [sum_range_zero]; unfold totalPrice; positivity
  | succ m =>
    rw [sum_range_succ']
    simp only [price, Nat.cast_zero,zero_add,pow_one]
    let w (n : ℕ) := f (n+2)*(z*q^2)^n / ((n+2).factorial : ℝ)
    have h (n : ℕ) :
        ((↑(n+1 : ℕ) + 1 : ℝ)*C^(n+1+1))*
          (u^2*q^6*(z*q^2)^n/((n+2).factorial : ℝ)) = u^2*q^6*w n := by
      unfold w f
      push_cast
      ring
    simp_rw [h,← mul_sum]
    refine (add_le_add_left
      (mul_le_mul_of_nonneg_left (hh m) (show 0 ≤ u^2*q^6 by positivity)) _).trans_eq ?_
    unfold totalPrice
    rw [← mul_assoc C z]
    ring

end
end YMCS.CountWords
