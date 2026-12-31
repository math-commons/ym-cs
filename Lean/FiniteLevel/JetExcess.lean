import JetErase
import JetPairSeries
/-!
# Counting the order left after the two marked quadratic factors

The excess counts every unmarked high power and the powers beyond two
at a marked letter. The leading surviving degree has zero excess.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

open YMCS.Vertices YMCS.CountableRows YMCS.Occurrence YMCS.TagMoment YMCS.TagStep
open YMCS.MarkedIntegral YMCS.Marked.Rows MeasureTheory
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
variable (V : Input ι α E ℂ) (P : Parameters) (j : Fin 2 ↪ ι)
  (tag : α → Option (Fin 2)) (v : α → ℂ)

variable [LinearOrder ι] [Fintype ι] (s : Spare P)
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Countable α]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (dim : Module.finrank ℝ E = 3) (row : Row V (twice P s)) (hv : ∀ a, ‖v a‖ ≤ 1)
  (hit : Support V j tag)

def Stationary : Prop := ∀ a, tag a ≠ none → V.p a = 1 → v a = 0 ∨ V.coeff a = 0

def excess (m : α →₀ ℕ) :=
  ∑ a ∈ m.support, (V.p a - (if tag a = none then 0 else 2)) * m a

omit [Countable α] in
lemma tally_count (m : α →₀ ℕ) :
    LinearTag.count tag m = tally tag 0 m + tally tag 1 m := by
  unfold LinearTag.count tally
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  cases ha : tag a with
  | none => simp
  | some i => fin_cases i <;> simp

include dim row

theorem selected_order (h : Stationary V tag v) (m : α →₀ ℕ)
    (live : selection V P j tag v s μ m ≠ 0) :
    highOrder V m = 4 + excess V tag m ∧ Even (highOrder V m) := by
  unfold selection two at live
  split at live
  next n =>
    have hh : jet V P s μ (active j {0,1}) (j 0) m ≠ 0 := right_ne_zero_of_mul live
    have ww : power v m ≠ 0 := left_ne_zero_of_mul live
    have ord (a) (ha : a ∈ m.support) : (if tag a = none then 0 else 2) ≤ V.p a := by
      split
      · omega
      next k =>
        have hp := V.pos a
        by_contra! p
        rcases h a k (by omega) with g|g
        · apply ww
          unfold power Finsupp.prod
          exact prod_eq_zero ha (by simp only [g,zero_pow (Finsupp.mem_support_iff.mp ha)])
        exact hh (erase_zero V P s μ dim row (mark_mem j) ha g)
    refine ⟨?_,Nat.not_odd_iff_even.mp (fun h' => hh (odd_zero V P s μ dim row (mark_mem j) m h'))⟩
    have k : LinearTag.count tag m = 2 := by rw [tally_count,n.1,n.2]
    rw [show 4 = 2 * LinearTag.count tag m by omega]
    unfold LinearTag.count highOrder excess Finsupp.sum
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    have b := ord a ha
    by_cases e : tag a = none
    · simp [e]
    simp only [if_neg e] at b ⊢
    rw [← add_mul,Nat.add_sub_of_le b]
  contradiction

theorem leading_support (h : Stationary V tag v) (m : α →₀ ℕ)
    (live : selection V P j tag v s μ m ≠ 0) (d : highOrder V m = 4) :
    ∀ a ∈ m.support, tag a ≠ none ∧ V.p a = 2 := by
  have u := (selected_order V P j tag v s μ dim row h m live).1
  have q : excess V tag m = 0 := by omega
  intro a ha
  have r := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp q a ha
  have p := V.pos a
  have y := (mul_eq_zero.mp r).resolve_right (Finsupp.mem_support_iff.mp ha)
  have b : tag a ≠ none := by
    intro e
    simp only [e,if_true,tsub_zero] at y
    omega
  refine ⟨b,?_⟩
  rw [if_neg b] at y
  by_contra bad
  unfold selection two at live
  split at live
  · rcases h a b (by omega) with g|g
    · apply (left_ne_zero_of_mul live : power v m ≠ 0)
      unfold power Finsupp.prod
      exact prod_eq_zero ha (by simp only [g,zero_pow (Finsupp.mem_support_iff.mp ha)])
    exact (right_ne_zero_of_mul live) (erase_zero V P s μ dim row (mark_mem j) ha g)
  contradiction

#print axioms selected_order
#print axioms leading_support
end YMCS.Curvature.Jet
end
