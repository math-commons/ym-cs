import WilsonSpaceTest
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!
# Weak generator tests imply the strong integral equation
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)

variable [CompleteSpace E]

open scoped Interval
variable {x y a b : E}


theorem scalar_equation (e : Tests φ x y) (p : ℕ) {z : ℂ} (h : z ∈ zone) (s : ℝ) :
    ⟪state φ p z,∫ t in (0:ℝ)..s, u.evolution t (Complex.I • y)⟫_ℂ =
      ⟪state φ p z,u.evolution s x - x⟫_ℂ := by
  have r := (innerSL ℂ (state φ p z)).intervalIntegral_comp_comm
    ((u.strong (Complex.I • y)).intervalIntegrable (μ:=volume) 0 s)
  simp only [innerSL_apply_apply] at r
  rw [← r,inner_sub_right]
  simpa only [u.evolves_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a:=(0:ℝ)) (b:=s) (fun t _ => weak_derivative u e p h t)
      ((continuous_const.inner (u.strong (Complex.I • y))).intervalIntegrable _ _)

theorem integral_equation (e : Tests φ x y) (s : ℝ) :
    (∫ t in (0:ℝ)..s, u.evolution t (Complex.I • y)) = u.evolution s x - x := by
  apply sub_eq_zero.mp
  apply u.detect
  rintro ⟨p,z,h⟩
  rw [← state_value (φ:=φ) p h,inner_eq_zero_symm,inner_sub_right,
    scalar_equation u e p h,sub_self]

theorem graph_iff_tests (x y : E) : graphAt u x y ↔ Tests φ x y := by
  refine ⟨graph_tests u,fun e => ?_⟩
  have f := u.strong (Complex.I • y)
  have d := intervalIntegral.integral_hasDerivAt_right (f.intervalIntegrable 0 0)
    f.aestronglyMeasurable.stronglyMeasurableAtFilter f.continuousAt
  rw [u.evolves_zero] at d
  simpa only [graphAt,integral_equation u e,sub_add_cancel] using d.add_const x

#print axioms scalar_equation
#print axioms integral_equation
#print axioms graph_iff_tests
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
