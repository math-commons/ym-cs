import RefDelete
/-! Complex-valued counterpart of the finite subset polynomial in
ym-torus/verification/TwistAudit/SpliceCumulantSum.lean. -/
noncomputable section
namespace YMCS.Wilson.Activity
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} [Fintype I]

def term (F : Finset I → ℂ) (x : Field I) (s : Finset I) :=
  F s * ∏ j ∈ s, x j

def partition (F : Finset I → ℂ) (x : Field I) :=
  ∑ s ∈ (univ : Finset I).powerset, term F x s

structure Factors (F : Finset I → ℂ) (K : I → I → ℂ) : Prop where
  empty : F ∅ = 1
  diag (i) : K i i = 0
  cap (i j) : ‖K i j‖ ≤ 1
  add (i) (s : Finset I) (h : i ∉ s) : F (insert i s) = F s * ∏ j ∈ s, K i j

variable {F : Finset I → ℂ} {K : I → I → ℂ}
    (h : Factors F K)
include h

theorem expand (i : I) (x : Field I) :
    partition F x = (∑ t ∈ (univ.erase i).powerset, term F x t) +
      x i * (∑ t ∈ (univ.erase i).powerset, term F (mask K i x) t) := by
  rw [partition,←insert_erase (mem_univ i),sum_powerset_insert (notMem_erase i univ),
    insert_erase (mem_univ i),mul_sum]
  congr 1
  apply sum_congr rfl
  intro t ht
  have p := notMem_mono (mem_powerset.mp ht) (notMem_erase i univ)
  rw [term,term,h.add i t p,prod_insert p]
  simp only [mask,prod_mul_distrib]
  ring

theorem rule : Rule (partition F) K := by
  refine ⟨?_,h.diag,h.cap,?_⟩
  · rw [partition,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp [term,h.empty]
    intro t _ ne
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr ne
    rw [term,prod_eq_zero hj rfl,mul_zero]
  intro i x y eq
  have g : mask K i y = mask K i x := by
    funext j
    by_cases p : j=i
    · simp [mask,p,h.diag]
    simp [mask,eq j p]
  have k : (∑ t ∈ (univ.erase i).powerset, term F y t) =
      ∑ t ∈ (univ.erase i).powerset, term F x t := by
    apply sum_congr rfl
    intro t ht
    unfold term
    congr 1
    apply prod_congr rfl
    exact fun j hj => eq j (mem_erase.mp (mem_powerset.mp ht hj)).1
  rw [expand h i y,expand h i x,expand h i (mask K i x),g,k,
    show mask K i x i = 0 by simp [mask,h.diag]]
  ring

namespace Ordered
variable (rank : I ↪ ℕ)

def half (L : I → I → ℂ) (i j : I) := if rank i < rank j then L i j else 1

def pairs (L : I → I → ℂ) (s : Finset I) :=
  ∏ i ∈ s, ∏ j ∈ s, half rank L i j

omit h [Fintype I] in
theorem factors (L : I → I → ℂ) (sym : ∀ i j, L i j = L j i)
    (self : ∀ i, L i i = 0) (cap : ∀ i j, ‖L i j‖ ≤ 1) : Factors (pairs rank L) L := by
  refine ⟨by simp [pairs],self,cap,?_⟩
  intro i s hi
  have q (j) (hj : j ∈ s) : L i j = half rank L i j * half rank L j i := by
    rcases lt_or_gt_of_ne (show rank i ≠ rank j by
      intro eq; exact hi ((rank.injective eq).symm ▸ hj)) with e|e
    · simp [half,e,not_lt_of_gt e]
    simp [half,e,not_lt_of_gt e,sym i j]
  have u : (∏ j ∈ s, L i j) = (∏ j ∈ s, half rank L i j) * ∏ j ∈ s, half rank L j i := by
    rw [←prod_mul_distrib]
    exact prod_congr rfl q
  rw [u]
  simp only [pairs,prod_insert hi,prod_mul_distrib,show half rank L i i = 1 by simp [half],one_mul]
  ring


end Ordered
end YMCS.Wilson.Activity

namespace YMCS.Wilson.Activity
open Finset
open scoped Classical
set_option autoImplicit false
variable {I : Type} [Fintype I]


theorem relative {Z : Field I → ℂ} {K : I → I → ℂ} {b a : I → ℝ}
    (h : Rule Z K) (m : Budget K b a)
    (x y : Field I) (hx : ∀ i, ‖x i‖ ≤ b i) (hy : ∀ i, ‖y i‖ ≤ b i) :
    Z x ≠ 0 ∧ Z y ≠ 0 ∧ ‖Z y / Z x - 1‖ ≤ Real.exp (cost a x y univ)-1 := by
  obtain ⟨p,q⟩ := control h m univ
  have u : Inside b univ x := fun i => ⟨hx i,by simp⟩
  have v : Inside b univ y := fun i => ⟨hy i,by simp⟩
  have nz := norm_pos_iff.mp (p x u)
  refine ⟨nz,norm_pos_iff.mp (p y v),?_⟩
  rw [div_sub_one nz,norm_div,div_le_iff₀ (p x u),mul_comm]
  exact q x y u v

#print axioms Ordered.factors
#print axioms rule
#print axioms relative
end YMCS.Wilson.Activity
