import SchurPenalty
/-!
# An arbitrary redundant Gaussian readout gives the Maxwell curvature law
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace


open ProbabilityTheory MeasureTheory
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : ℕ+} {B : E →L[ℝ] Config L} {m n : ℕ}

theorem Readout.tests (a : Readout form B) :
    MaxwellTests ((stdGaussian E).map B) := by
  intro F h
  obtain ⟨w,s,t⟩ := a (dual F)
  have e (z : E) : F (B z) = ⟪w,z⟫ := (represent h (B z)).symm.trans (t z)
  constructor
  · rw [integral_map B.continuous.aemeasurable F.continuous.aestronglyMeasurable]
    exact integral_strongDual_stdGaussian (F.comp B)
  refine ⟨B w,fun x => (s x).trans (represent h x),?_⟩
  rw [integral_map (f:=fun A => F A * F A) B.continuous.aemeasurable
    (F.continuous.mul F.continuous).aestronglyMeasurable]
  simp only [e]
  exact gaussian_inner _ _

theorem Readout.flux (a : Readout form B) :
    ((stdGaussian E).map B).map (curvature L) = (law L).map (curvature L) := by
  letI : IsGaussian ((stdGaussian E).map B) :=
    (IsGaussian.hasGaussianLaw_id.map B).isGaussian_map
  exact a.tests.flux

theorem Readout.lower (a : Readout form B) (e : L.val = 8*m*n) (u : 0 < m) (v : 2 ≤ n) :
    threshold ≤ (n:ℝ)^6 * ∫ z, observable L n (B z) ∂stdGaussian E := by
  letI : IsGaussian ((stdGaussian E).map B) :=
    (IsGaussian.hasGaussianLaw_id.map B).isGaussian_map
  have t := a.tests.lower e u v
  rw [integral_map B.continuous.aemeasurable (continuous_pair L n).aestronglyMeasurable] at t
  exact t

#print axioms Readout.tests
#print axioms Readout.flux
#print axioms Readout.lower

end YMCS.Curvature.Block
