import LoopTimeSpectrum
/-!
# Scalar positive spectral measures of the transfer semigroup
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Transfer
variable (A : CommonTime.Flow E)

variable [CompleteSpace E]

def test (x : E) : CompactlySupportedContinuousMap Band ℝ →ₗ[ℝ] ℝ where
  toFun f := (⟪x,calculus A f.toContinuousMap x⟫_ℂ).re
  map_add' f g := by
    change (⟪x,calculus A (f.toContinuousMap + g.toContinuousMap) x⟫_ℂ).re = _
    rw [map_add,_root_.add_apply,inner_add_right,Complex.add_re]
  map_smul' r f := by
    change (⟪x,calculus A (r • f.toContinuousMap) x⟫_ℂ).re = _
    rw [map_smul,_root_.smul_apply,← Complex.coe_smul,inner_smul_right]
    simp

def functional (x : E) : CompactlySupportedContinuousMap Band ℝ →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (test A x) fun f h =>
    (Complex.nonneg_iff.mp (((ContinuousLinearMap.nonneg_iff_isPositive _).mp
      (calculus_positive A (f:=f.toContinuousMap) (fun z => h z))).inner_nonneg_right x)).1

def distribution (x : E) : Measure Band := RealRMK.rieszMeasure (functional A x)

instance finite_distribution (x : E) : IsFiniteMeasure (distribution A x) := by
  unfold distribution
  infer_instance

lemma integrate (x : E) (f : C(Band,ℝ)) :
    ∫ z, f z ∂distribution A x = (⟪x,calculus A f x⟫_ℂ).re :=
  RealRMK.integral_rieszMeasure (functional A x)
    (CompactlySupportedContinuousMap.continuousMapEquiv f)

theorem spectral (x : E) (t : ℝ≥0) :
    ∫ z : Band, z.val ^ (t:ℝ) ∂distribution A x = (⟪x,A.T t x⟫_ℂ).re := by
  have h := integrate A x (mode t)
  rw [calculus_mode] at h
  exact h

theorem spectral_complex (x : E) (t : ℝ≥0) :
    ⟪x,A.T t x⟫_ℂ = (∫ z : Band, z.val ^ (t:ℝ) ∂distribution A x : ℝ) := by
  have h := (Complex.nonneg_iff.mp (((ContinuousLinearMap.nonneg_iff_isPositive _).mp
    (positive A t)).inner_nonneg_right x)).2
  rw [spectral]
  exact Complex.ext rfl h.symm

theorem mass (x : E) : (distribution A x).real Set.univ = ‖x‖^2 := by
  have h := spectral A x 0
  simpa only [NNReal.coe_zero,Real.rpow_zero,integral_const,smul_eq_mul,mul_one,
    A.start,← RCLike.re_to_complex,inner_self_eq_norm_sq] using h

end Transfer

#print axioms Transfer.integrate
#print axioms Transfer.spectral
#print axioms Transfer.spectral_complex
#print axioms Transfer.mass

end YMCS.Torus.WilsonLoop.Time
