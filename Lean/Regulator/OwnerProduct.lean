import Activities

/-!
# Sorting by the maximizing high variable

These are algebraic identities. At a fixed realization the corresponding
functions are simply elements of a commutative semiring. A term indexed by
a set of lists occurs precisely when its owners are distinct.
-/

open Finset

namespace YMCS.OwnerProduct

variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [CommSemiring R]

def coord (o : κ → ι) (f : κ → R) (L : Finset κ) (i : ι) : R :=
  1 + ∑ k ∈ L with o k = i, f k

open scoped Classical in
noncomputable def take (o : κ → ι) (f : κ → R) (P : Finset κ) : R :=
  if Set.InjOn o (P : Set κ) then ∏ k ∈ P, f k else 0

theorem omit_owner (o : κ → ι) (f : κ → R) {k : κ} {L : Finset κ} (hn : k ∉ L) :
    (∑ P ∈ L.powerset, take o f (insert k P)) =
      f k * ∑ P ∈ (L.filter (fun j => o j ≠ o k)).powerset, take o f P := by
  classical
  let B := L.filter (fun j => o j ≠ o k)
  have ne : ∀ P ∈ L.powerset, k ∉ P := fun _ hp h => hn (mem_powerset.mp hp h)
  have e : (∑ P ∈ B.powerset, take o f (insert k P)) =
      ∑ P ∈ L.powerset, take o f (insert k P) := by
    apply sum_subset (powerset_mono.mpr (filter_subset _ _))
    intro P hp h
    have hit : o k ∈ o '' (P : Set κ) := by
      by_contra no
      apply h
      refine mem_powerset.mpr ?_
      intro j hj
      exact mem_filter.mpr ⟨mem_powerset.mp hp hj, fun hjk => no ⟨j,hj,hjk⟩⟩
    have hm := Set.injOn_insert (f := o) (s := (P : Set κ)) (ne P hp)
    simp only [take, coe_insert, hm, hit, not_true_eq_false, and_false, if_false]
  rw [← e, mul_sum]
  apply sum_congr rfl
  intro P hp
  have hP := mem_powerset.mp hp
  have hno : o k ∉ o '' (P : Set κ) := by
    rintro ⟨j,hj,e⟩
    exact (mem_filter.mp (hP hj)).2 e
  have hkp : k ∉ P := fun h => hn (mem_filter.mp (hP h)).1
  have hm := Set.injOn_insert (f := o) (s := (P : Set κ)) hkp
  simp only [take, coe_insert, hm, hno, not_false_eq_true, and_true, prod_insert hkp]
  split <;> simp

theorem coord_insert (o : κ → ι) (f : κ → R) {k : κ} {L : Finset κ} (hn : k ∉ L)
    {A : Finset ι} (ha : o k ∈ A) :
    ∏ i ∈ A, coord o f (insert k L) i =
      (∏ i ∈ A, coord o f L i) +
      f k * ∏ i ∈ A, coord o f (L.filter (fun j => o j ≠ o k)) i := by
  let B := L.filter (fun j => o j ≠ o k)
  have same : (∏ i ∈ A.erase (o k), coord o f (insert k L) i) =
      ∏ i ∈ A.erase (o k), coord o f L i := by
    apply prod_congr rfl
    intro i hi
    simp only [coord, filter_insert, if_neg (Ne.symm (mem_erase.mp hi).1)]
  have excluded : (∏ i ∈ A, coord o f B i) =
      ∏ i ∈ A.erase (o k), coord o f L i := by
    have none : B.filter (fun j => o j = o k) = ∅ := by
      exact filter_eq_empty_iff.mpr (fun _ hj => (mem_filter.mp hj).2)
    have one : coord o f B (o k) = 1 := by rw [coord,none,sum_empty,add_zero]
    rw [← mul_prod_erase _ _ ha, one, one_mul]
    apply prod_congr rfl
    intro i hi
    have e : B.filter (fun j => o j = i) = L.filter (fun j => o j = i) := by
      ext j
      simp only [B, mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,
        fun h => ⟨⟨h.1, h.2.symm ▸ (mem_erase.mp hi).1⟩, h.2⟩⟩
    rw [coord, coord, e]
  have main : coord o f (insert k L) (o k) = coord o f L (o k) + f k := by
    rw [coord, filter_insert, if_pos rfl, sum_insert (fun h => hn (mem_filter.mp h).1), coord]
    ring
  rw [excluded, ← mul_prod_erase A (coord o f (insert k L)) ha,
    ← mul_prod_erase A (coord o f L) ha, same, main, add_mul]

theorem sorted (o : κ → ι) (f : κ → R) (L : Finset κ) {A : Finset ι}
    (h : ∀ k ∈ L, o k ∈ A) :
    (∑ P ∈ L.powerset, take o f P) = ∏ i ∈ A, coord o f L i := by
  classical
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with he | ⟨k,hk⟩
    · simp [he, coord, take]
    let B := L.erase k
    have nn : k ∉ B := notMem_erase _ _
    have sub : B ⊂ L := erase_ssubset hk
    have sub' : B.filter (fun j => o j ≠ o k) ⊂ L :=
      Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) sub
    have v := ih B sub (fun j hj => h j (sub.1 hj))
    have v' := ih _ sub' (fun j hj => h j (sub'.1 hj))
    have step := coord_insert o f nn (h k hk)
    have e : insert k B = L := insert_erase hk
    rw [← e, sum_powerset_insert nn, omit_owner o f nn, v, v', step]

end YMCS.OwnerProduct
