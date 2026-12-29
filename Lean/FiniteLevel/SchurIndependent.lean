import SchurControl
/-!
# The recursive standard Gaussian integrates each high triple independently
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open ProbabilityTheory MeasureTheory
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (WithLp 2 (E × G))] [BorelSpace (WithLp 2 (E × G))]

theorem std_product :
    ((stdGaussian E).prod (stdGaussian G)).map (WithLp.toLp 2) =
      stdGaussian (WithLp 2 (E × G)) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply,integral_map (WithLp.prod_continuous_toLp 2 E G).aemeasurable
    (by fun_prop)]
  simp only [WithLp.prod_inner_apply,Complex.ofReal_add,add_mul,
    Complex.exp_add]
  rw [integral_prod_mul (fun x : E => Complex.exp (↑⟪x,t.ofLp.1⟫ * Complex.I))
    (fun y : G => Complex.exp (↑⟪y,t.ofLp.2⟫ * Complex.I)),← charFun_apply,← charFun_apply,
    charFun_stdGaussian,charFun_stdGaussian,charFun_stdGaussian,← Complex.exp_add]
  have h := congrArg Complex.ofReal (WithLp.prod_norm_sq_eq_of_L2 t)
  push_cast at h
  rw [h]
  change _ = Complex.exp (-((‖t.ofLp.1‖:ℂ)^2 + (‖t.ofLp.2‖:ℂ)^2) / 2)
  congr 1
  ring

theorem integrate_high {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : WithLp 2 (E × G) → V} (g : Continuous F)
    (i : Integrable F (stdGaussian (WithLp 2 (E × G)))) :
    (∫ z, F z ∂stdGaussian (WithLp 2 (E × G))) =
      ∫ x, ∫ y, F (WithLp.toLp 2 (x,y)) ∂stdGaussian G ∂stdGaussian E := by
  rw [← std_product (E:=E) (G:=G)] at i ⊢
  have c := (WithLp.prod_continuous_toLp 2 E G).measurable
  rw [integral_map c.aemeasurable g.aestronglyMeasurable]
  exact integral_prod _ (i.comp_measurable c)

#print axioms std_product
#print axioms integrate_high

end YMCS.Curvature.Block
