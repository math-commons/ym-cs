import ParityGaussianStage
/-!
# Transport of a quadratic observable up to a constant

Reflection of the centered high law cancels the cross term. A
quadratic observable may already carry an arbitrary constant.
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

def QuadraticPart (f : E → ℝ) : Prop :=
  ∀ a b, f (a+b) + f (a-b) = 2*f a + 2*(f b - f 0)

variable {f : E → ℝ} (L : F →L[ℝ] E) (H : Z →L[ℝ] E)

theorem quadratic_shift (p : Poly f) (q : QuadraticPart f) (a : E) :
    (Average.pushed H a).eval f - (Average.pushed H 0).eval f = f a - f 0 := by
  have u : Integrable (fun z => f (a + H z)) (stdGaussian Z) :=
    ((p.split (ContinuousLinearMap.id ℝ E) H).right a).integrable _
  let R : Z ≃ₗᵢ[ℝ] Z := LinearIsometryEquiv.neg ℝ
  have e := integral_map (μ:=stdGaussian Z) R.continuous.aemeasurable
    (show Continuous (fun z => f (a + H z)) from
      p.continuous.comp (continuous_const.add H.continuous)).aestronglyMeasurable
  rw [stdGaussian_map] at e
  have row : Integrable (fun z => f (a - H z)) (stdGaussian Z) := by
    have v := ((p.split (ContinuousLinearMap.id ℝ E) (-H)).right a).integrable (stdGaussian Z)
    simpa only [_root_.neg_apply,ContinuousLinearMap.id_apply,sub_eq_add_neg] using v
  have eq : (∫ z, f (a + H z) ∂stdGaussian Z) = ∫ z, f (a - H z) ∂stdGaussian Z := by
    simp only [show ∀ z, R z = -z from fun _ => rfl,map_neg,sub_eq_add_neg] at e ⊢
    exact e
  have t := integral_add u row
  have m := (p.pull H).integrable (stdGaussian Z)
  have g : (∫ z, f (a + H z) + f (a - H z) ∂stdGaussian Z) =
      2*f a + 2*((∫ z, f (H z) ∂stdGaussian Z) - f 0) := by
    simp only [show ∀ z, f (a + H z) + f (a - H z) = 2*f a + 2*(f (H z) - f 0) from
      fun z => q a (H z)]
    have r : Integrable (fun z => 2 * (f (H z) - f 0)) (stdGaussian Z) :=
      (m.sub (integrable_const (f 0))).const_mul 2
    rw [integral_add (integrable_const _) r,
      integral_const,integral_const_mul,integral_sub m (integrable_const _)]
    simp
  simp only [Average.pushed,zero_add]
  linarith only [eq,t,g]

theorem quadratic_mean (p : Poly f) (q : QuadraticPart f) (y : F) :
    (Stage.gaussian L H).mean f y - (Stage.gaussian L H).mean f 0 = f (L y) - f 0 := by
  simpa only [Stage.mean,Stage.gaussian,map_zero] using quadratic_shift H p q (L y)

theorem quadratic_next (p : Poly f) (q : QuadraticPart f) :
    QuadraticPart ((Stage.gaussian L H).mean f) := by
  intro a b
  have k := quadratic_mean L H p q
  have x := k (a+b)
  have y := k (a-b)
  rw [map_add] at x
  rw [map_sub] at y
  linarith only [x,y,k a,k b,q (L a) (L b)]

#print axioms quadratic_shift
#print axioms quadratic_mean
#print axioms quadratic_next
end YMCS.Curvature.Block.Matching
end
