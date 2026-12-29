import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Finite fermion sectors

Choosing coordinates on a set of occupied one-particle states gives
the Cauchy–Binet formula by grouping a multilinear row expansion.
An arbitrary common ordering of each subset suffices.
-/

namespace YMCS.Sector
open Finset Matrix Equiv
noncomputable section

abbrev State (I : Type*) (k : ℕ) := {s : Finset I // s.card = k}

variable {I : Type*} {k : ℕ}

def enumerate (s : State I k) : Fin k ≃ s.val :=
  (Fintype.equivFinOfCardEq (by simp [s.property])).symm

def pick (s : State I k) : Fin k → I := fun i => (enumerate s i).val

theorem pick_inj (s : State I k) : Function.Injective (pick s) :=
  fun _ _ h => (enumerate s).injective (Subtype.ext h)

theorem pick_mem (s : State I k) (i : Fin k) : pick s i ∈ s.val :=
  (enumerate s i).property

def word (u : State I k × Perm (Fin k)) := pick u.1 ∘ u.2

theorem range (u : State I k × Perm (Fin k)) (x : I) :
    x ∈ Set.range (word u) ↔ x ∈ u.1.val := by
  constructor
  · rintro ⟨i,rfl⟩
    exact pick_mem u.1 _
  · intro hx
    obtain ⟨i,hi⟩ := (u.2.trans (enumerate u.1)).surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩

theorem distinct : Function.Injective (word (I := I) (k := k)) := by
  rintro ⟨s,f⟩ ⟨t,g⟩ same
  have h : s = t := by
    apply Subtype.ext
    ext x
    exact (range (s,f) x).symm.trans ((congrArg (fun r => x ∈ Set.range r)
      same).to_iff.trans (range (t,g) x))
  subst t
  exact Prod.ext rfl (Equiv.ext fun i => pick_inj s (congrFun same i))

theorem onto (f : Fin k → I) (hf : Function.Injective f) : f ∈ Set.range word := by
  classical
  let s : State I k := ⟨univ.image f,by rw [card_image_of_injective _ hf, card_univ,Fintype.card_fin]⟩
  let v : Fin k → s.val := fun i => ⟨f i,mem_image_of_mem _ (mem_univ _)⟩
  have inv : Function.Bijective v := by
    constructor
    · exact fun _ _ h => hf (congrArg Subtype.val h)
    · rintro ⟨x,hx⟩
      obtain ⟨i,_,e⟩ := mem_image.mp hx
      exact ⟨i,Subtype.ext e⟩
  refine ⟨(s,(Equiv.ofBijective v inv).trans (enumerate s).symm),?_⟩
  funext i
  simp [word,pick,v]

variable {R : Type*} [CommRing R] [Fintype I]

theorem lines (A : Matrix (Fin k) I R) (B : Matrix I (Fin k) R) :
    det (A*B) = ∑ f : Fin k → I, (∏ i, A i (f i)) * det (B.submatrix f id) := by
  let D := (detRowAlternating : (Fin k → R) [⋀^(Fin k)]→ₗ[R] R)
  let g := fun (i : Fin k) (j : I) => A i j • B j
  have eq : (A*B) = (fun i => ∑ j, g i j) := by
    ext i j
    simp [g,Matrix.mul_apply]
  change D (A*B) = _
  rw [eq]
  refine (D.toMultilinearMap.map_sum g).trans (sum_congr rfl fun f _ => ?_)
  exact D.map_smul_univ (fun i => A i (f i)) (fun i => B (f i))

theorem cauchy_binet (A : Matrix (Fin k) I R) (B : Matrix I (Fin k) R) :
    det (A*B) = ∑ s : State I k, det (A.submatrix id (pick s)) * det (B.submatrix (pick s) id) := by
  let u := fun f : Fin k → I => (∏ i, A i (f i)) * det (B.submatrix f id)
  rw [lines]
  have rearrange : ∑ f, u f = ∑ w, u (word w) := by
    symm
    refine Fintype.sum_of_injective word distinct _ u ?_ (fun _ => rfl)
    intro f hf
    have h : ¬Function.Injective f := fun e => hf (onto f e)
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i,j,h,ne⟩ := h
    have rows : (B.submatrix f id) i = (B.submatrix f id) j := by
      ext; simp [h]
    simp [u,det_zero_of_row_eq ne rows]
  refine rearrange.trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [← det_transpose (A.submatrix _ _),det_apply',sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  have d : det (B.submatrix (word (s,σ)) id) =
      (↑↑(Perm.sign σ) : R) * det (B.submatrix (pick s) id) :=
    det_permute σ (B.submatrix (pick s) id)
  unfold u
  rw [d,← mul_assoc,mul_comm (∏ i, _)]
  rfl

end
end YMCS.Sector
