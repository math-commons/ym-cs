import ParityGaussianPolynomial
import CurlWhite
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
/-!
# A vanishing moment on two independent Gaussian copies

The direction (-t a, a) belongs to the kernel of (x,y) ↦ x + t y.
Reflection in its orthogonal complement fixes any observable of x + t y
and negates the scalar factor in the integral.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Curvature.Block.Matching
variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem normal_zero (T : E →L[ℝ] F) (a : E) (h : T a = 0) {f : F → ℝ}
    (g : Continuous f) :
    (∫ z, f (T z) * ⟪a,z⟫ ∂stdGaussian E) = 0 := by
  let R := (ℝ ∙ a)ᗮ.reflection
  have s (z : E) : T (R z) = T z := by
    unfold R
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
    simp [h]
  have b : R a = -a :=
    Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg (Submodule.mem_span_singleton_self a)
  have u (z : E) : ⟪a,R z⟫ = -⟪a,z⟫ := by
    have m := R.inner_map_map a z
    rw [b,inner_neg_left] at m
    linarith
  have q : Continuous (fun z => f (T z) * ⟪a,z⟫) :=
    (g.comp T.continuous).mul (continuous_const.inner continuous_id)
  have e := integral_map (μ:=stdGaussian E) R.continuous.aemeasurable
    q.aestronglyMeasurable
  rw [stdGaussian_map] at e
  simp only [s,u,mul_neg,integral_neg] at e
  linarith

abbrev Twin (E : Type) := WithLp 2 (E × E)

def mix (t : ℝ) : Twin E →L[ℝ] E :=
  WithLp.fstL 2 ℝ E E + t • WithLp.sndL 2 ℝ E E

def normal (t : ℝ) (a : E) : Twin E := WithLp.toLp 2 (-t • a, a)

variable [MeasurableSpace (Twin E)] [BorelSpace (Twin E)]

omit [MeasurableSpace E] [BorelSpace E] in
theorem mixed_zero (t : ℝ) (a : E) {f : E → ℝ} (h : Poly f) :
    (∫ z : Twin E, f (z.ofLp.1 + t • z.ofLp.2) *
      (⟪a,z.ofLp.2⟫ - t * ⟪a,z.ofLp.1⟫) ∂stdGaussian (Twin E)) = 0 := by
  have d : mix t (normal t a) = 0 := by
    change -t • a + t • a = 0
    rw [neg_smul,neg_add_cancel]
  have k := normal_zero _ _ d h.continuous
  refine Eq.trans (integral_congr_ae ?_) k
  filter_upwards with z
  change f (mix t z) * _ = _
  rw [WithLp.prod_inner_apply]
  change _ = f (mix t z) * (⟪-t • a,z.ofLp.1⟫ + ⟪a,z.ofLp.2⟫)
  rw [real_inner_smul_left]
  ring

#print axioms normal_zero
#print axioms mixed_zero
end YMCS.Curvature.Block.Matching
end
