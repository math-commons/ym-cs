import JetChartFormula
/-!
# The pair prefix through order three away from the stationary point
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep Torus Torus.Vacuum
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (j : Fin 2 ↪ ι) (t : α → Option (Fin 2)) (v : α → ℂ)
    (s : Spare P) (row : Row V (twice P s))

def tangentOnly (a : α) := if t a ≠ none ∧ V.p a = 1 then v a else 0

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma tangent_weight (m : α →₀ ℕ) :
    power (tangentOnly V t v) m =
      if ∀ a ∈ m.support, t a ≠ none ∧ V.p a = 1 then power v m else 0 := by
  split
  next h =>
    unfold power Finsupp.prod
    apply prod_congr rfl
    exact fun a ha => by simp only [tangentOnly,if_pos (h a ha)]
  next h =>
    push Not at h
    obtain ⟨a,ha,t'⟩ := h
    have e : ¬ (t a ≠ none ∧ V.p a = 1) := fun q => t' q.1 q.2
    unfold power Finsupp.prod
    exact prod_eq_zero ha (by simp only [tangentOnly,if_neg e,zero_pow (Finsupp.mem_support_iff.mp ha)])

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma tangent_order (m : α →₀ ℕ) (h : ∀ a ∈ m.support, t a ≠ none ∧ V.p a = 1) :
    highOrder V m = LinearTag.count t m := by
  unfold highOrder Finsupp.sum LinearTag.count
  exact sum_congr rfl (fun a ha => by simp [(h a ha).2,(h a ha).1])

include row

lemma tangent_support (m : α →₀ ℕ) (live : selection V P j t v s volume m ≠ 0)
    (low : highOrder V m < 4) :
    ∀ a ∈ m.support, t a ≠ none ∧ V.p a = 1 := by
  unfold selection two at live
  split at live
  next n =>
    have hh : jet V P s volume (active j {0,1}) (j 0) m ≠ 0 := right_ne_zero_of_mul live
    have e := Nat.not_odd_iff_even.mp (fun h =>
      hh (odd_zero V P s volume Slice.triple_dim row (mark_mem j) m h))
    have k : LinearTag.count t m = 2 := by rw [tally_count,n.1,n.2]
    let r := ∑ a ∈ m.support, (V.p a - (if t a = none then 0 else 1)) * m a
    have q : highOrder V m = LinearTag.count t m + r := by
      unfold highOrder Finsupp.sum LinearTag.count r
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      have b := V.pos a
      split
      · simp
      change V.p a * m a = m a + (V.p a - 1) * m a
      conv_rhs => lhs; rw [← one_mul (m a)]
      rw [← add_mul,Nat.add_sub_of_le b]
    have z : r = 0 := by obtain ⟨w,b⟩ := e; omega
    intro a ha
    have u := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z a ha
    have y := (mul_eq_zero.mp u).resolve_right (Finsupp.mem_support_iff.mp ha)
    have g := V.pos a
    split at y
    · omega
    exact ⟨by assumption, by omega⟩
  contradiction

theorem tangent_project (m : α →₀ ℕ) :
    (if highOrder V m < 4 then selection V P j t v s volume m else 0) =
      selection V P j t (tangentOnly V t v) s volume m := by
  by_cases a : ∀ z ∈ m.support, t z ≠ none ∧ V.p z = 1
  · by_cases b : tally t 0 m = 1 ∧ tally t 1 m = 1
    · have o := tangent_order V t m a
      rw [tally_count,b.1,b.2] at o
      simp only [selection,two,panel,tangent_weight,if_pos a,if_pos (show highOrder V m < 4 by omega)]
    simp [selection,two,b]
  have d : (if highOrder V m < 4 then selection V P j t v s volume m else 0) = 0 := by
    split
    next u =>
      by_contra h
      exact a (tangent_support V P j t v s row m h u)
    rfl
  rw [d]
  simp only [selection,two,panel,tangent_weight,if_neg a,zero_mul,ite_self]

#print axioms tangent_project
end YMCS.Curvature.Jet
end
