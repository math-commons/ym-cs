import JetQuadraticBulk
/-!
# Identifying the remaining bulk input as a quartic polynomial
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped ComplexConjugate Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    {n : ℕ} (tag : α → Option (Fin n)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin n ↪ ι) (hit : Support V j tag)


def fourth (X : ι → Colour.Triple) :=
  ∑' a, if V.p a = 2 ∧ V.d a = 4 then item V (twice P s) tag v none X a else 0

include row hv

omit [Countable α] in
lemma grade_sum (X : ι → Colour.Triple) :
    Summable (fun a => if V.p a = 2 then item V (twice P s) tag v none X a else 0) := by
  refine Summable.of_norm_bounded (CountableRows.terms V _ (CountableRows.fixed V _ row) X).norm ?_
  intro a
  unfold item
  split_ifs
  · exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hv a))
  all_goals simp

omit [Countable α] in
theorem remove_quadratic (X : ι → Colour.Triple) :
    curvature V P tag v s X - phase V P tag (keep V tag v) s X =
      (fourth V P tag v s X).im + (U V P tag v s 1 X).re * drift V P tag v s X := by
  have a (z) : ‖keep V tag v z‖ ≤ 1 := by
    rw [keep]
    split
    · exact hv _
    simp
  have e : U V P tag v s 2 X - U V P tag (keep V tag v) s 2 X =
      fourth V P tag v s X := by
    unfold U part fourth
    rw [← (grade_sum V P tag v s row hv X).tsum_sub (grade_sum V P tag _ s row a X)]
    apply tsum_congr
    intro z
    have d := V.extra z
    by_cases t : V.p z = 2
    · rw [t] at d
      by_cases q : tag z = none
      · rcases d with d|d <;> norm_num [keep,item,q,t,d]
      simp [item,q]
    simp [t]
  rw [curvature,phase,phase,← e,Complex.sub_im]
  ring

#print axioms remove_quadratic
end YMCS.Curvature.Jet.Response
end
