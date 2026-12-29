import LoopMarkedLeading
import LoopMarkedLog

/-!
# Removing the dummy from each exact homogeneous source
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.Occurrence YMCS.TagStep
open YMCS.Marked.XJ.Match.Compatible
variable {ι α β γ : Type} [LinearOrder ι]
    (V : Input ι α Colour.Triple ℂ) (W : Input ι β Colour.Triple ℂ)
    (U : Input ι γ Colour.Triple ℂ) (P : Parameters)
variable [LinearOrder (ι ⊕ Fin 1)] [Fintype ι]
    (s : Spare P) (v : α → ℂ) (w : β → ℂ) (z : γ → ℂ)
    (rv : Row V P) (rw : Distributed W P) (ru : Target U P)
    (hv : ∀ a, ‖v a‖ ≤ 1) (hw : ∀ a, ‖w a‖ ≤ 1) (hz : ∀ a, ‖z a‖ ≤ 1)



def grain (v : α → ℂ) (n : ℕ) (X : ι → Colour.Triple) :=
  ∑' a, if V.p a = n then v a * V.term P X a else 0

omit [LinearOrder ι] [Fintype ι] [LinearOrder (ι ⊕ Fin 1)] in
lemma grain_scale (k : ℂ) (n : ℕ) (X : ι → Colour.Triple) :
    grain V P (fun a => k * v a) n X = k * grain V P v n X := by
  simp only [grain,← tsum_mul_left,mul_ite,mul_zero,mul_assoc]

omit [LinearOrder (ι ⊕ Fin 1)] in
lemma at_full (n : ℕ) (X : ι → Colour.Triple) :
    High.band V P v univ n X = grain V P v n X := by
  simp [High.band,grain]

omit [LinearOrder ι] [Fintype ι] [LinearOrder (ι ⊕ Fin 1)] in
lemma grain_split {χ ψ : Type} (f : χ ⊕ ψ → ℂ) (a : Summable f) :
    (∑' i, f i) = (∑' i, f (Sum.inl i)) + (∑' i, f (Sum.inr i)) :=
  Summable.tsum_sum (f:=f) (a.comp_injective Sum.inl_injective)
    (a.comp_injective Sum.inr_injective)

include rv rw ru hv hw hz in
lemma mixed_high (k : ℂ) (hk : ‖k‖ ≤ 1) (n : ℕ) (X : ι ⊕ Fin 1 → Colour.Triple) :
    High.band (augmented V W U) (twice P s) (multiplyTarget v w z k) univ n X =
      grain V P v n (X ∘ left) + grain W P w n (X ∘ left) + k * grain U P z n (X ∘ left) := by
  have b : ∀ a, ‖multiplyTarget v w z k a‖ ≤ 1 :=
    mix_disk v w (fun a => k*z a) hv hw (fun i =>
      (norm_mul_le _ _).trans (mul_le_one₀ hk (norm_nonneg _) (hz i)))
  have c := (High.sample_source_sum (augmented V W U) (twice P s) _ b
    (augmented_row V W U P s rv rw ru) univ n X).summable
  simp only [subset_univ,if_true] at c
  rw [at_full,← grain_scale]
  exact (grain_split _ c).trans (congrArg (fun a : ℂ => a + _)
    (grain_split _ (c.comp_injective Sum.inl_injective)))

omit [LinearOrder (ι ⊕ Fin 1)] in
lemma missing_mem (i j : ι) : i ∈ missing j ↔ i ≠ j := by simp [missing]

omit [LinearOrder ι] in
lemma mixed_low (k : ℂ) (n : ℕ) (X : ι ⊕ Fin 1 → Colour.Triple) :
    High.band (augmented V W U) (twice P s) (multiplyTarget v w z k) (missing (right 0)) n X =
      grain (join V W) P (Sum.elim v w) n (X ∘ left) := by
  unfold High.band
  rw [← Function.Injective.tsum_eq (g:=@Sum.inl (α ⊕ β) γ) Sum.inl_injective]
  · unfold grain
    apply tsum_congr
    intro a
    have m : (augmented V W U).S (Sum.inl a) ⊆ missing (right 0) := by
      intro i hi
      exact (missing_mem _ _).mpr (fun e => skip ((join V W).S a) _ (e ▸ hi))
    simp only [if_pos m]
    rfl
  rintro (a|a) h
  · exact ⟨a,rfl⟩
  have m : ¬ (augmented V W U).S (Sum.inr a) ⊆ missing (right 0) :=
    fun d => (missing_mem _ _).mp (d (mem_insert_self _ _)) rfl
  exact False.elim (h (by simp [m]))

#print axioms grain_scale
#print axioms at_full
#print axioms grain_split
#print axioms mixed_high
#print axioms mixed_low
end YMCS.Torus.WilsonLoop.Marked
