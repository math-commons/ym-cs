import ParityCrossLinear
/-!
# Scaling an additive quadratic part in the presence of a constant
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace YMCS.Curvature.Block.Matching
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {f : E → ℝ} (p : Poly f) (q : QuadraticPart f)
include q

omit [NormedSpace ℝ E] in
lemma QuadraticPart.diagonal (x : E) :
    crossTerm f x x = 2 * (f x - f 0) := by
  have e := q x x
  rw [sub_self] at e
  unfold crossTerm
  linarith only [e]

include p in
theorem QuadraticPart.scale (x : E) (r : ℝ) :
    f (r • x) - f 0 = r^2 * (f x - f 0) := by
  have e (y : E) : crossTerm f y (r • x) = r * crossTerm f y x :=
    map_smul (crossLinear p q y) r x
  have k := e (r • x)
  rw [q.diagonal,cross_symm f (r • x) x,e,q.diagonal] at k
  linarith only [k]

#print axioms QuadraticPart.scale
end YMCS.Curvature.Block.Matching
end
