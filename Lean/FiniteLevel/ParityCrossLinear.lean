import ParityPolarForm
/-!
# Linear forms of the high field from the mixed quadratic terms
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace YMCS.Curvature.Block.Matching
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {f : E → ℝ}
omit [NormedSpace ℝ E] in
theorem cross_symm (f : E → ℝ) (x z : E) : crossTerm f x z = crossTerm f z x := by
  unfold crossTerm
  rw [add_comm]
  ring

def crossLinear (p : Poly f) (q : QuadraticPart f) (a : E) : E →L[ℝ] ℝ :=
  let B : E →+ ℝ := {
    toFun := crossTerm f a
    map_zero' := by simp [crossTerm]
    map_add' := by intro x y; rw [cross_symm,q.cross_add,cross_symm f x,cross_symm f y] }
  let c : Continuous B := (p.crossTerm a).continuous
  ⟨B.toRealLinearMap c,c⟩

lemma cross_linear (p : Poly f) (q : QuadraticPart f) (a z : E) :
    crossLinear p q a z = crossTerm f a z := rfl

#print axioms crossLinear
#print axioms cross_linear
end YMCS.Curvature.Block.Matching
end
