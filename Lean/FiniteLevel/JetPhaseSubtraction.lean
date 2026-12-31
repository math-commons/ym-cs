import JetQuadraticBulk
/-!
# Subtract a measured quadratic kernel before Gaussian integration
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace YMCS.Curvature.Jet.Response
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (A B K : Ω → ℝ)

structure Moments (f p g q : Ω → ℝ) : Prop where
  vacuum : Integrable A μ
  first : Integrable (fun X => B X * p X + A X * f X) μ
  second : Integrable (fun X => B X * q X + A X * g X) μ
  product : Integrable (fun X => B X * (f X * q X + p X * g X) + A X * (f X * g X)) μ

theorem subtract_mean (f p : Ω → ℝ)
    (a : Integrable A μ) (k : Integrable K μ)
    (t : Integrable (fun X => B X * p X + A X * f X) μ)
    (u : Integrable (fun X => K X * f X) μ) :
    oddMean μ A B f p - cov μ K f = oddMean μ (fun X => A X - K X) B f p := by
  have x : (fun X => B X * p X + (A X - K X) * f X) =
      (fun X => B X * p X + A X * f X - K X * f X) := by
    ext
    ring
  rw [oddMean,cov,oddMean,x,integral_sub a k,integral_sub t u]
  ring

theorem subtract_phase (f p g q : Ω → ℝ) (m : Moments μ A B f p g q)
    (t : Moments μ K (fun _ => 0) f p g q) :
    oddPair μ A B f p g q - third μ K f g =
      oddPair μ (fun X => A X - K X) B f p g q := by
  have a := subtract_mean μ A B K f p m.vacuum t.vacuum m.first (by simpa using t.first)
  have b := subtract_mean μ A B K g q m.vacuum t.vacuum m.second (by simpa using t.second)
  have c := subtract_mean μ A B K _ _ m.vacuum t.vacuum m.product (by simpa using t.product)
  rw [oddPair,third,oddPair,← a,← b,← c]
  ring

#print axioms subtract_phase
end YMCS.Curvature.Jet.Response
end
