import JetBands
/-!
# Projection onto quadratic marked letters

In the leading shell, evaluation of the log can be performed with
every unmarked letter and every nonquadratic marked letter switched
off. The remaining integral has the bare conditioned product law.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace YMCS.Curvature.Jet
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep Torus Torus.Vacuum
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    {n : ℕ} (j : Fin n ↪ ι) (tag : α → Option (Fin n)) (v : α → ℂ)
    (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (hit : Support V j tag)

def quad (a : α) := if tag a ≠ none ∧ V.p a = 2 then v a else 0

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma quad_bound (hv : ∀ a, ‖v a‖ ≤ 1) (a : α) : ‖quad V tag v a‖ ≤ 1 := by
  rw [quad]
  split <;> simp [hv]

omit [LinearOrder ι] [Fintype ι] [Countable α] in
theorem quad_weight (m : α →₀ ℕ) :
    power (quad V tag v) m =
      if ∀ a ∈ m.support, tag a ≠ none ∧ V.p a = 2 then power v m else 0 := by
  split
  next h =>
    unfold power Finsupp.prod
    apply prod_congr rfl
    exact fun a ha => by simp only [quad,if_pos (h a ha)]
  next h =>
    push Not at h
    obtain ⟨a,ha,t⟩ := h
    have e : ¬ (tag a ≠ none ∧ V.p a = 2) := fun q => t q.1 q.2
    unfold power Finsupp.prod
    exact prod_eq_zero ha (by simp only [quad,if_neg e,zero_pow (Finsupp.mem_support_iff.mp ha)])

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma quad_order (m : α →₀ ℕ) (h : ∀ a ∈ m.support, tag a ≠ none ∧ V.p a = 2) :
    highOrder V m = 2 * LinearTag.count tag m := by
  unfold highOrder Finsupp.sum LinearTag.count
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  simp only [(h a ha).2,if_neg (h a ha).1]

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma empty_density : density V P tag (quad V tag v) = fun _ => 1 := by
  funext X
  have z (a : α) : TagMoment.item V P tag (quad V tag v) none X a = 0 := by
    by_cases h : tag a = none <;> simp [TagMoment.item,h,quad]
  simp [TagMoment.density,TagMoment.field,z]

variable (e : Fin 2 ↪ ι) (t : α → Option (Fin 2))

include row in
lemma pair_project (g : Stationary V t v) (m : α →₀ ℕ) :
    (if highOrder V m = 4 then selection V P e t v s volume m else 0) =
      selection V P e t (quad V t v) s volume m := by
  by_cases a : ∀ z ∈ m.support, t z ≠ none ∧ V.p z = 2
  · by_cases b : tally t 0 m = 1 ∧ tally t 1 m = 1
    · have o := quad_order V t m a
      rw [tally_count,b.1,b.2] at o
      simp only [selection,two,panel,quad_weight,if_pos a,if_pos o]
    simp [selection,two,b]
  have d : (if highOrder V m = 4 then selection V P e t v s volume m else 0) = 0 := by
    split
    next u =>
      by_contra h
      exact a (leading_support V P e t v s volume Slice.triple_dim row g m h u)
    rfl
  rw [d]
  simp only [selection,two,panel,quad_weight,if_neg a,zero_mul,ite_self]

#print axioms pair_project
end YMCS.Curvature.Jet
end
