import ParityQuadraticMean
/-!
# Mixed terms of a quadratic observable with arbitrary constant part
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace YMCS.Curvature.Block.Matching
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]


def crossTerm (f : E → ℝ) (a z : E) := f (a+z) - f a - (f z - f 0)

variable {f : E → ℝ}

theorem Poly.crossTerm (p : Poly f) (a : E) : Poly (Matching.crossTerm f a) :=
  (((p.split (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E)).right a).sub
    (.const _)).sub (p.sub (.const _))

namespace QuadraticPart
variable (q : QuadraticPart f)
include q
omit [NormedSpace ℝ E]

theorem even (z : E) : f (-z) = f z := by
  have h := q 0 z
  rw [zero_add,zero_sub] at h
  linarith only [h]

theorem cross_neg (a z : E) : crossTerm f a (-z) = -crossTerm f a z := by
  unfold crossTerm
  rw [q.even,← sub_eq_add_neg]
  linarith only [q a z]

theorem neg_cross (a z : E) : crossTerm f (-a) z = -crossTerm f a z := by
  have m := q.cross_neg z a
  simp only [crossTerm,add_comm z] at m
  unfold crossTerm
  linarith only [m]

theorem cross_parallelogram (a b z : E) :
    crossTerm f (a+b) z + crossTerm f (a-b) z = 2 * crossTerm f a z := by
  have e := q (a+z) b
  rw [add_right_comm a z b,show a+z-b = a-b+z by abel] at e
  unfold crossTerm
  linarith only [e,q a b]

theorem cross_add (a b z : E) :
    crossTerm f (a+b) z = crossTerm f a z + crossTerm f b z := by
  have k := q.cross_parallelogram b a z
  rw [add_comm b a,← neg_sub a b,q.neg_cross] at k
  linarith only [k,q.cross_parallelogram a b z]

theorem cross_sub (a b z : E) :
    crossTerm f (a-b) z = crossTerm f a z - crossTerm f b z := by
  rw [sub_eq_add_neg,q.cross_add,q.neg_cross,sub_eq_add_neg]

end QuadraticPart
#print axioms Poly.crossTerm
#print axioms QuadraticPart.cross_add
#print axioms QuadraticPart.cross_sub
end YMCS.Curvature.Block.Matching
end
