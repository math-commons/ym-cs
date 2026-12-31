import ParityPolarTriple
/-!
# Quadratic dependence of Gaussian insertions on a retained field
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace YMCS.Curvature.Block.Matching
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {f g h : E → ℝ}

namespace QuadraticPart
omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma add (q : QuadraticPart f) (s : QuadraticPart g) :
    QuadraticPart (fun a => f a + g a) := by
  intro a b
  linarith only [q a b,s a b]

omit [NormedSpace ℝ E] in
lemma offset (q : QuadraticPart f) (c : ℝ) : QuadraticPart (fun a => f a - c) := by
  intro a b
  linarith only [q a b]

lemma pull (q : QuadraticPart f) (L : F →L[ℝ] E) :
    QuadraticPart (fun a => f (L a)) := by
  intro a b
  simp only [map_add,map_sub,map_zero]
  exact q _ _
end QuadraticPart

namespace Average
variable (μ : Average E)

omit [NormedSpace ℝ F] in
theorem quadratic_eval {k : F → E → ℝ} (a : ∀ x, Poly (k x))
    (b : ∀ z, QuadraticPart (fun x => k x z)) :
    QuadraticPart (fun x => μ.eval (k x)) := by
  intro x y
  have h : (fun z => k (x+y) z + k (x-y) z) =
      fun z => 2 * k x z + 2 * (k y z - k 0 z) := funext fun z => b z x y
  rw [← μ.add (a _) (a _),h,μ.add ((Poly.const 2).mul (a x))
    ((Poly.const 2).mul ((a y).sub (a 0))),μ.scale,μ.scale,μ.sub (a y) (a 0)]

omit [NormedSpace ℝ E] in
theorem quadratic_mixed (q : QuadraticPart f) (s : QuadraticPart g) (z : E) :
    QuadraticPart (fun a => mixed f g a z) := by
  intro x y
  simp only [mixed,q.cross_add,s.cross_add,q.cross_sub,s.cross_sub]
  simp only [crossTerm,zero_add]
  ring

theorem quadratic_pair (p : Poly f) (q : QuadraticPart f) (r : Poly g) (s : QuadraticPart g) :
    QuadraticPart (fun a => μ.eval (mixed f g a)) :=
  μ.quadratic_eval (fun a => mixed_poly a p r) (quadratic_mixed q s)

theorem quadratic_insertion (b : Poly h)
    (p : Poly f) (q : QuadraticPart f) (r : Poly g) (s : QuadraticPart g) :
    QuadraticPart (μ.insertion h f g) := by
  have e : μ.insertion h f g =
      fun a => μ.eval (fun z => μ.fluct h z * mixed f g a z) :=
    funext fun a => (μ.fluct_product b (mixed_poly a p r)).symm
  rw [e]
  apply μ.quadratic_eval (fun a => (μ.fluct_poly b).mul (mixed_poly a p r))
  intro z x y
  rw [← mul_add,quadratic_mixed q s z x y]
  ring

#print axioms quadratic_pair
#print axioms quadratic_insertion
end Average
end YMCS.Curvature.Block.Matching
end
