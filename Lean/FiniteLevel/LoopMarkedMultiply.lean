import LoopMarkedBucket

/-!
# Submultiplicativity on a finite lower set of monomials
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

variable {α : Type} (m : α →₀ ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)

def differences : Finset (Σ _ : α →₀ ℕ, α →₀ ℕ) := (below m).sigma below

def splitPair (i : Σ _ : α →₀ ℕ, α →₀ ℕ) := (i.2,i.1-i.2)

lemma split_identical (i : Σ _ : α →₀ ℕ, α →₀ ℕ) (h : i ∈ differences m) :
    (splitPair i).1 + (splitPair i).2 = i.1 :=
  add_tsub_cancel_of_le ((below_iff _ _).mp (mem_sigma.mp h).2)

lemma sum_divisors (f g : (α →₀ ℕ) → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i ∈ below m, ∑ j ∈ below i, f j * g (i-j)) ≤
      (∑ i ∈ below m, f i) * (∑ i ∈ below m, g i) := by
  have a : Set.InjOn (splitPair (α:=α)) ↑(differences m) := by
    intro i hi j hj e
    have o := congrArg (fun z => z.1 + z.2) e
    rw [split_identical m i hi,split_identical m j hj] at o
    exact Sigma.ext o (heq_of_eq (congrArg Prod.fst e))
  have b : (differences m).image splitPair ⊆ below m ×ˢ below m := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have h := mem_sigma.mp hi
    have u := (below_iff _ _).mp h.1
    have v := (below_iff _ _).mp h.2
    exact mem_product.mpr ⟨(below_iff _ _).mpr (v.trans u),
      (below_iff _ _).mpr (tsub_le_self.trans u)⟩
  rw [Finset.sum_sigma',sum_mul]
  simp_rw [mul_sum]
  have z := sum_le_sum_of_subset_of_nonneg (f:=fun x => f x.1 * g x.2) b
    (fun i _ _ => mul_nonneg (hf _) (hg _))
  rw [sum_image a,sum_product] at z
  exact z

include hw
theorem bucket_mul (X Y : Taylor α) :
    bucket m w (X*Y) ≤ bucket m w X * bucket m w Y := by
  refine le_trans ?_ (sum_divisors m (fun n => amount w n * ‖entry n X‖)
    (fun n => amount w n * ‖entry n Y‖)
    (fun n => mul_nonneg (amount_pos w hw n) (norm_nonneg _))
    (fun n => mul_nonneg (amount_pos w hw n) (norm_nonneg _)))
  apply sum_le_sum
  intro i _
  rw [entry_product]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (amount_pos w hw i)).trans_eq ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have f : amount w j * amount w (i-j) = amount w i := by
    rw [← amount_add,add_tsub_cancel_of_le ((below_iff _ _).mp hj)]
  rw [← f,norm_mul]
  ring

lemma bucket_pow (X : Taylor α) (j : ℕ) : bucket m w (X^j) ≤ (bucket m w X)^j := by
  induction j with
  | zero => rw [pow_zero,pow_zero,bucket_one]
  | succ j ih =>
    rw [pow_succ,pow_succ]
    exact (bucket_mul m w hw _ _).trans (mul_le_mul_of_nonneg_right ih (bucket_pos m w hw _))

#print axioms split_identical
#print axioms sum_divisors
#print axioms bucket_mul
#print axioms bucket_pow
end YMCS.Torus.WilsonLoop.Marked.High
