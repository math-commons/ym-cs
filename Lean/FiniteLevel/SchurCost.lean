import SchurVariance
/-!
# Controlling every physical quadratic by its coefficient sum independently of the grid
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus hiding face
open ProbabilityTheory MeasureTheory
variable {L : ℕ+} {β : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {C : Schur.Cov (cube L)} {τ : ℝ} {J : E →L[ℝ] Config L}
variable {ι : Type} [Fintype ι] [MeasurableSpace E] [BorelSpace E]

def quad (a : ι → ℂ) (i j : ι → Wire L) (x : Config L) : ℂ :=
  ∑ k, a k * ((x (i k).1 (i k).2.1 (i k).2.2 * x (j k).1 (j k).2.1 (j k).2.2:ℝ):ℂ)

def Physical (f : Config L → ℂ) : Prop := ∀ x y, flat (x-y) → f x = f y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma physical_rep {f : Config L → ℂ} (p : Physical f) (J : E →L[ℝ] Config L) :
    (fun z => f (J z)) = fun z => f (sectionMap J z) :=
  funext fun z => (p _ _ (section_flat J z)).symm

lemma quad_average (a : ι → ℂ) (i j : ι → Wire L) (J : E →L[ℝ] Config L) :
    (∫ z, quad a i j (sectionMap J z) ∂stdGaussian E) =
      ∑ k, a k * (⟪row J (i k),row J (j k)⟫:ℂ) := by
  change (∫ z, ∑ k, a k * ((tailField J z (i k) * tailField J z (j k):ℝ):ℂ)
    ∂stdGaussian E) = _
  simp only [tailField_eq]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun k _ => ?_
    rw [integral_const_mul,integral_complex_ofReal,gaussian_inner]
  exact fun k _ => (gaussian_integrable _ _).ofReal.const_mul _

variable (r : Schur.Orbit τ (cube L) β C) (ht : 0 < τ) (h : Readout (metric β C) J)
include r ht h

theorem quadratic_cost (a : ι → ℂ) (i j : ι → Wire L)
    (p : Physical (quad a i j)) :
    (Schur.floorMetric τ * β) * ‖∫ z, quad a i j (J z) ∂stdGaussian E‖ ≤ 3 * ∑ k, ‖a k‖ := by
  rw [physical_rep p J,quad_average]
  have t := mul_pos (Schur.floor_pos ht) (Schur.history (r.history ht)).1
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) t.le).trans ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_left_comm,mul_comm 3]
  exact mul_le_mul_of_nonneg_left (cross r ht h (i k) (j k)) (norm_nonneg _)

#print axioms physical_rep
#print axioms quad_average
#print axioms quadratic_cost

end YMCS.Curvature.Block
