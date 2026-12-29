import LoopMarkedTruncate

/-!
# Only the letters occurring in one monomial enter its truncated coefficient bound
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

open YMCS.Curvature.Jet
variable {α ι E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input ι α E ℂ) (P : Parameters)
    (m : α →₀ ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)

def part (B : Finset ι) (X : ι → E) (a : α) : Taylor α :=
  if V.S a ⊆ B then (label V).term P X a else 0

def raw (B : Finset ι) (X : ι → E) := ∑' a, part V P B X a

lemma entry_term (X : ι → E) (a : α) (n : α →₀ ℕ) :
    entry n ((label V).term P X a) =
      if Finsupp.single a 1 = n then V.term P X a else 0 := by
  rw [Input.term,AbsoluteSeries.scale]
  simp only [label,SpatialCost.readAtom]
  split
  · rfl
  · rw [smul_zero]

lemma bucket_term (X : ι → E) (a : α) :
    bucket m w ((label V).term P X a) = if a ∈ m.support then w a * ‖V.term P X a‖ else 0 := by
  have k : Finsupp.single a 1 ∈ below m ↔ a ∈ m.support := by
    rw [below_iff,Finsupp.single_le_iff,Finsupp.mem_support_iff,Nat.one_le_iff_ne_zero]
  rw [bucket]
  split
  · rename_i h
    rw [sum_eq_single_of_mem _ (k.mpr h),entry_term,if_pos rfl,amount_unit]
    intro n _ hn
    rw [entry_term,if_neg hn.symm,norm_zero,mul_zero]
  rename_i h
  apply sum_eq_zero
  intro n hn
  have ne : Finsupp.single a 1 ≠ n := fun e => h (k.mp (e.symm ▸ hn))
  rw [entry_term,if_neg ne,norm_zero,mul_zero]

variable [LinearOrder ι] [Fintype ι]
    (row : Row V P)
include row

lemma sum_raw (B : Finset ι) (X : ι → E) : HasSum (part V P B X) (raw V P B X) := by
  apply Summable.hasSum
  apply ((terms (label V) P (fixed (label V) P (Occurrence.retain V P row)) X).indicator
    {a | V.S a ⊆ B}).congr
  intro a
  simp [part,Set.indicator]

lemma raw_constant (B : Finset ι) (X : ι → E) : entry 0 (raw V P B X) = 0 := by
  have g := (projection 0).hasSum (sum_raw V P row B X)
  apply g.unique
  apply (hasSum_zero (α:=ℂ) (β:=α)).congr_fun
  intro a
  change projection 0 (part V P B X a) = 0
  rw [part]
  split
  · change entry 0 _ = 0
    rw [entry_term,if_neg (by simp)]
  rw [map_zero]

include hw in
lemma raw_cost (B : Finset ι) (X : ι → E) :
    bucket m w (raw V P B X) ≤ ∑ a ∈ m.support, w a * ‖V.term P X a‖ := by
  have d : HasSum (fun a => if a ∈ m.support then w a * ‖V.term P X a‖ else 0)
      (∑ a ∈ m.support, w a * ‖V.term P X a‖) := by
    let g := fun a => if a ∈ m.support then w a * ‖V.term P X a‖ else 0
    have b : HasSum g (∑ a ∈ m.support, g a) :=
      hasSum_sum_of_ne_finset_zero (by intro a ha; exact if_neg ha)
    have e : (∑ a ∈ m.support, g a) = ∑ a ∈ m.support, w a * ‖V.term P X a‖ :=
      sum_congr rfl fun i hi => if_pos hi
    rw [e] at b
    exact b
  apply bucket_limit m w hw (sum_raw V P row B X) d
  intro a
  rw [part]
  split
  · rw [bucket_term]
  rw [bucket_zero]
  split
  · exact mul_nonneg (hw _) (norm_nonneg _)
  exact le_rfl

#print axioms entry_term
#print axioms bucket_term
#print axioms raw_constant
#print axioms raw_cost
end YMCS.Torus.WilsonLoop.Marked.High
