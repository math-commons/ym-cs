import RootSplit

/-!
Invariance under any injection of a patch, with an arbitrary number
of unused variables outside. Only the ratios at one position enter.
-/

namespace YMCS.PatchIdentity
open Finset RootSplit
noncomputable section

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
  {Z : Finset ι → ℂ} {g : ι → Finset ι → ℂ}
  (H : Data Z g) (p : κ ↪ ι)

omit [DecidableEq κ] [DecidableEq ι] in
theorem subsets (U : Finset κ) :
    (U.map p).powerset = U.powerset.map (mapEmbedding p).toEmbedding := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · intro T ht
    obtain ⟨S,hS,rfl⟩ := mem_map.mp ht
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hS))
  · simp

include H in
theorem inactive {x y : ι} (off : ∀ A, delta Z x A = delta Z x (A.erase y))
    {T : Finset ι} (hit : y ∈ T) : g x T = 0 := by
  have z : cut y (g x) T = (fun _ => (0:ℂ)) T := by
    apply invert _ T
    intro A
    rw [strip,H.localSum,H.localSum,off A,sub_self]
    simp [zeta]
  simpa [cut,hit] using z

variable [Fintype ι] [Fintype κ]

def onPatch (p : κ ↪ ι) (g : ι → Finset ι → ℂ) (x : κ) (S : Finset κ) :=
  g (p x) (S.map p)

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
theorem scan (g : ι → Finset ι → ℂ) (x : κ) (U : Finset κ) :
    zeta (onPatch p g x) U = zeta (g (p x)) (U.map p) := by
  unfold zeta
  rw [subsets,sum_map]
  rfl

omit [DecidableEq κ] in
include H in
theorem reduce (x : κ)
    (off : ∀ y ∉ univ.map p, ∀ A, delta Z (p x) A = delta Z (p x) (A.erase y)) :
    part g (p x) = part (onPatch p g) x := by
  unfold part zeta
  rw [← sum_subset (powerset_mono.mpr (subset_univ (univ.map p))),subsets,sum_map]
  · apply sum_congr rfl
    intro U _
    change g (p x) (U.map p) / ((U.map p).card:ℂ) = _
    rw [card_map]
    rfl
  intro T _ hn
  obtain ⟨y,hy,miss⟩ := not_subset.mp (mt mem_powerset.mpr hn)
  rw [inactive H (off y miss) hy,zero_div]

variable {ι' : Type*} [DecidableEq ι'] [Fintype ι']
  {Z' : Finset ι' → ℂ} {g' : ι' → Finset ι' → ℂ}
  (K : Data Z' g') (q : κ ↪ ι')

include H K in
theorem equal (x : κ)
    (off : ∀ y ∉ univ.map p, ∀ A, delta Z (p x) A = delta Z (p x) (A.erase y))
    (off' : ∀ y ∉ univ.map q, ∀ A, delta Z' (q x) A = delta Z' (q x) (A.erase y))
    (patch : ∀ U : Finset κ, Z (U.map p) = Z' (U.map q)) :
    part g (p x) = part g' (q x) := by
  have e : onPatch p g x = onPatch q g' x := by
    apply funext
    apply invert
    intro U
    rw [scan,scan,H.localSum,K.localSum,delta,delta,← map_erase,← map_erase,patch,patch]
  rw [reduce H p x off,reduce K q x off']
  simp only [part,e]

end
end YMCS.PatchIdentity
