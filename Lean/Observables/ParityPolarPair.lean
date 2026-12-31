import ParityPolarReflection
/-!
# Background dependence of the Gaussian pair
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

def mixed (f g : E → ℝ) (a z : E) := crossTerm f a z * crossTerm g a z

theorem mixed_poly (p : Poly f) (r : Poly g) : Poly (mixed f g a) :=
  (p.crossTerm a).mul (r.crossTerm a)

theorem cov_shift (p : Poly f) (q : QuadraticPart f) (r : Poly g) (s : QuadraticPart g) :
    (pushed H a).cov f g - (pushed H 0).cov f g = (pushed H 0).eval (mixed f g a) := by
  let m := pushed H 0
  rw [sub_eq_iff_eq_add,cov_product _ p r,cov_product _ p r,
    ← m.add (mixed_poly a p r) ((m.fluct_poly p).mul (m.fluct_poly r))]
  apply symmetrize H a (((pushed H a).fluct_poly p).mul ((pushed H a).fluct_poly r))
  intro z
  simp only [m,mixed,fluct_plus H a p q,fluct_plus H a r s,
    fluct_minus H a p q,fluct_minus H a r s]
  ring

theorem fluct_product (p : Poly f) (q : Poly g) :
    μ.eval (fun z => μ.fluct f z * g z) = μ.cov f g := by
  have h : μ.cov (μ.fluct f) g = μ.cov f g := μ.cov_centered q p _
  rw [← h,cov,μ.fluct_zero p,zero_mul,sub_zero]

#print axioms cov_shift
#print axioms fluct_product
end Average
end YMCS.Curvature.Block.Matching
end
