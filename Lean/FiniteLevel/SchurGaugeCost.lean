import SchurGaugeBound
/-!
# Grid-uniform expectation bounds for gradient-invariant quadratic remainders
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

variable {ι : Type} [Fintype ι]

section

variable [MeasurableSpace E] [BorelSpace E]
variable (b : ι → ℂ) (i j : ι → Wire L)
  (p : GradientInvariant (quad b i j))

include p

theorem gauge_integrable (J : E →L[ℝ] Config L) :
    Integrable (fun z => quad b i j (J z)) (stdGaussian E) := by
  rw [gradient_rep p J]
  simp only [quad,row_gauge]
  exact integrable_finsetSum _ fun k _ => (gaussian_integrable _ _).ofReal.const_mul _

lemma gauge_average (J : E →L[ℝ] Config L) :
    (∫ z, quad b i j (J z) ∂stdGaussian E) =
      ∑ k, b k * (⟪gaugeRow J (i k),gaugeRow J (j k)⟫:ℂ) := by
  rw [gradient_rep p J]
  simp only [quad,row_gauge]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun k _ => ?_
    rw [integral_const_mul,integral_complex_ofReal,gaussian_inner]
  exact fun k _ => (gaussian_integrable _ _).ofReal.const_mul _

theorem gauge_cost (r : Schur.Orbit τ (cube L) β C) (ht : 0 < τ)
    (h : Readout (metric β C) J) (a : Balanced (M:=cube L) τ β J) :
    β * ‖∫ z, quad b i j (J z) ∂stdGaussian E‖ ≤ allowance τ * ∑ k, ‖b k‖ := by
  rw [gauge_average b i j p J]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Schur.history (r.history ht)).1.le).trans ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_left_comm,mul_comm (allowance τ)]
  exact mul_le_mul_of_nonneg_left (gauge_cross r ht h a (i k) (j k)) (norm_nonneg _)

end

theorem Frame.cost (s : Frame τ (cube L) β C) (ht : 0 < τ)
    (b : ι → ℂ) (i j : ι → Wire L) (p : GradientInvariant (quad b i j)) :
    β * ‖s.avg (quad b i j)‖ ≤ allowance τ * ∑ k, ‖b k‖ := by
  letI : MeasurableSpace s.space := borel _
  letI : BorelSpace s.space := ⟨rfl⟩
  exact gauge_cost b i j p s.orbit ht s.exactness.readout s.balance

#print axioms gauge_integrable
#print axioms gauge_average
#print axioms gauge_cost
#print axioms Frame.cost

end YMCS.Curvature.Block
