import SchurGaugeRow
/-!
# Variance and cross-moment bounds after restoring constant links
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

def allowance (τ : ℝ) := 6 / Schur.floorMetric τ + 4*τ

variable (r : Schur.Orbit τ (cube L) β C) (ht : 0 < τ)
  (h : Readout (metric β C) J) (a : Balanced (M:=cube L) τ β J)
include r ht h a

theorem gauge_bound (i : Wire L) : β * ‖gaugeRow J i‖^2 ≤ allowance τ := by
  have v : β * ‖row J i‖^2 ≤ 3 / Schur.floorMetric τ := by
    rw [le_div_iff₀ (Schur.floor_pos ht),mul_comm]
    simpa only [mul_assoc] using variance r ht h i
  have b := harmonic_bound ht a i.1 i.2.2
  have t : ‖gaugeRow J i‖^2 ≤ 2*‖row J i‖^2 + 2*‖harmonicRow J i.1 i.2.2‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖row J i‖ - ‖harmonicRow J i.1 i.2.2‖)]
  refine (mul_le_mul_of_nonneg_left t (Schur.history (r.history ht)).1.le).trans ?_
  unfold allowance
  rw [div_eq_mul_inv] at v ⊢
  linarith only [v,b]

theorem gauge_cross (i j : Wire L) :
    β * |⟪gaugeRow J i,gaugeRow J j⟫| ≤ allowance τ := by
  have e : |⟪gaugeRow J i,gaugeRow J j⟫| ≤ ‖gaugeRow J i‖ * ‖gaugeRow J j‖ := by
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) (gaugeRow J i) (gaugeRow J j)
  have b : |⟪gaugeRow J i,gaugeRow J j⟫| ≤ (‖gaugeRow J i‖^2 + ‖gaugeRow J j‖^2)/2 :=
    e.trans (by nlinarith [sq_nonneg (‖gaugeRow J i‖-‖gaugeRow J j‖)])
  refine (mul_le_mul_of_nonneg_left b (Schur.history (r.history ht)).1.le).trans ?_
  linarith only [gauge_bound r ht h a i,gauge_bound r ht h a j]

#print axioms gauge_bound
#print axioms gauge_cross

end YMCS.Curvature.Block
