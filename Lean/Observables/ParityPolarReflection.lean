import ParityPolarMoment
import ParityPolarForm
/-!
# Reflection around an arbitrary retained background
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

theorem symmetrize (p : Poly f)
    (e : ∀ z, f (a + z) + f (a - z) = 2 * g z) :
    (pushed H a).eval f = (pushed H 0).eval g := by
  let R : Z ≃ₗᵢ[ℝ] Z := LinearIsometryEquiv.neg ℝ
  let m := gaussian (stdGaussian Z)
  have d : Poly (fun z => f (a + H z)) :=
    (p.split (ContinuousLinearMap.id ℝ E) H).right a
  have c := integral_map (μ:=stdGaussian Z) R.continuous.aemeasurable
    d.continuous.aestronglyMeasurable
  rw [stdGaussian_map] at c
  have t : m.eval (fun z => f (a + H z)) = m.eval (fun z => f (a + H (R z))) := c
  have i := m.add d (d.pull R.toContinuousLinearEquiv.toContinuousLinearMap)
  have b : (fun z => f (a + H z) + f (a + H (R z))) =
      fun z => 2 * g (H z) := by
    funext z
    rw [show R z = -z from rfl,map_neg,← sub_eq_add_neg,e]
  change m.eval (fun z => f (a + H z) + f (a + H (R z))) =
    m.eval (fun z => f (a + H z)) + m.eval (fun z => f (a + H (R z))) at i
  rw [b,m.scale,← t] at i
  have h : m.eval (fun z => f (a + H z)) = m.eval (fun z => g (H z)) := by
    linarith only [i]
  simpa only [m,gaussian,pushed,zero_add] using h

theorem fluct_plus (p : Poly f) (q : QuadraticPart f) (z : E) :
    (pushed H a).fluct f (a+z) = (pushed H 0).fluct f z + crossTerm f a z := by
  unfold fluct crossTerm
  linarith only [quadratic_shift H p q a]

theorem fluct_minus (p : Poly f) (q : QuadraticPart f) (z : E) :
    (pushed H a).fluct f (a-z) = (pushed H 0).fluct f z - crossTerm f a z := by
  rw [sub_eq_add_neg,fluct_plus H a p q,q.cross_neg]
  simp only [fluct,q.even,sub_eq_add_neg]

#print axioms symmetrize
#print axioms fluct_plus
#print axioms fluct_minus
end Average
end YMCS.Curvature.Block.Matching
end
