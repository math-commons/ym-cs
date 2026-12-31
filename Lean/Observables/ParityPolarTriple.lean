import ParityPolarPair
/-!
# Three ways to insert a pair of mixed terms in the third cumulant
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace YMCS.Curvature.Block.Matching
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
namespace Average
variable (μ : Average E) {f g h : E → ℝ}
variable (H : Z →L[ℝ] E) (a : E)

def insertion (h f g : E → ℝ) (a : E) := μ.cov h (mixed f g a)

theorem third_shift (b : Poly h) (c : QuadraticPart h)
    (p : Poly f) (q : QuadraticPart f) (r : Poly g) (s : QuadraticPart g) :
    (pushed H a).third h f g - (pushed H 0).third h f g =
      (pushed H 0).insertion h f g a + (pushed H 0).insertion f h g a +
      (pushed H 0).insertion g h f a := by
  let m := pushed H 0
  let n := pushed H a
  have u := (m.fluct_poly b).mul (mixed_poly a p r)
  have v := (m.fluct_poly p).mul (mixed_poly a b r)
  have w := (m.fluct_poly r).mul (mixed_poly a b p)
  have t := (m.fluct_poly b).mul ((m.fluct_poly p).mul (m.fluct_poly r))
  unfold insertion
  rw [sub_eq_iff_eq_add,third_product _ b p r,third_product _ b p r,
    ← m.fluct_product b (mixed_poly a p r),← m.fluct_product p (mixed_poly a b r),
    ← m.fluct_product r (mixed_poly a b p),← m.add u v,← m.add (u.add v) w,
    ← m.add ((u.add v).add w) t]
  apply symmetrize H a ((n.fluct_poly b).mul ((n.fluct_poly p).mul (n.fluct_poly r)))
  intro z
  simp only [m,n,mixed,fluct_plus H a b c,fluct_plus H a p q,fluct_plus H a r s,
    fluct_minus H a b c,fluct_minus H a p q,fluct_minus H a r s]
  ring

#print axioms third_shift
end Average
end YMCS.Curvature.Block.Matching
end
