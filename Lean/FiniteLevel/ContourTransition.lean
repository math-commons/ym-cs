import ContourReturn
import ContourIteration
/-!
# Using one joint law for both monotonicity and the signed transition
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour

open MeasureTheory Real YMCS.Marked.FiniteLevel.Depth
variable {N i d : ℕ} {D : Data} {α : ℕ → ℝ} {C : ℝ}

inductive Transition (D : Data) (i : ℕ) (f : Fiber) : Prop where
  | from_guard {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
      {μ : Measure X} {ν : Measure Y} [SFinite μ] [IsProbabilityMeasure ν]
      {u : Guard X Y} {w : X → ℂ} {p c : ℝ}
      (hf : MeasurableSet u.fail)
      (hw : Integrable w μ) (hp : Integrable (u.peak w) μ)
      (hi : Integrable (u.charge w) (μ.prod ν))
      (a : Integrable (u.cap.indicator (Guard.base w)) (μ.prod ν))
      (b : Integrable (u.accept.indicator (Guard.base w)) (μ.prod ν))
      (peak : (∫ x, u.peak w x ∂μ) ≤ p * (∫ x, ‖w x‖ ∂μ))
      (mismatch : ν.real u.fail ≤ c)
      (total : p+c ≤ D.h i)
      (large : (∫ x, ‖w x‖ ∂μ) = D.M i)
      (first : (∫ z, u.cap.indicator (Guard.base w) z ∂μ.prod ν) = D.Z i)
      (last : (∫ z, u.accept.indicator (Guard.base w) z ∂μ.prod ν) = D.Z (i+1))
      (cap : (∫ z, ‖u.cap.indicator (Guard.base w) z‖ ∂μ.prod ν) = D.T i)
      (out : (∫ z, ‖u.accept.indicator (Guard.base w) z‖ ∂μ.prod ν) = f.positive) :
      Transition D i f

theorem Transition.bounds {f : Fiber} (h : Transition D i f) :
    ‖D.Z i - D.Z (i+1)‖ ≤ D.h i * D.M i ∧ D.T i ≤ f.positive + D.h i * D.M i := by
  cases h with
  | @from_guard X Y _ _ μ ν _ _ u w p c hf hw hp hi a b peak mismatch total large
      first last cap out =>
    obtain ⟨s,t⟩ := u.both w hf hw hp hi a b peak mismatch
    rw [first,last,large] at s
    rw [cap,out,large] at t
    have nn : 0 ≤ D.M i := by
      rw [← large]
      exact integral_nonneg (fun _ => norm_nonneg _)
    have y := mul_le_mul_of_nonneg_right total nn
    exact ⟨s.trans y,t.trans (add_le_add_right y _)⟩

#print axioms Transition.bounds

end YMCS.Contour
