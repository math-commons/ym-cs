import SchurGreen
/-!
# Local link representatives have bounded weighted covariance at every depth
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
abbrev Wire (L : ℕ+) := Fourier.Color × Point L × Axis
def row (J : E →L[ℝ] Config L) (i : Wire L) : E :=
  ((whiten L).comp J).adjoint (linkVector L i.1 i.2.1 i.2.2)

abbrev tailField (J : E →L[ℝ] Config L) (z : E) (i : Wire L) : ℝ :=
  sectionMap J z i.1 i.2.1 i.2.2

theorem tailField_eq (J : E →L[ℝ] Config L) (z : E) (i : Wire L) :
    tailField J z i = ⟪row J i,z⟫ := by
  rw [row,ContinuousLinearMap.adjoint_inner_left,real_inner_comm]
  rfl

variable (r : Schur.Orbit τ (cube L) β C) (ht : 0 < τ)
  (h : Readout (metric β C) J)
include r ht h

theorem variance (i : Wire L) : (Schur.floorMetric τ * β) * ‖row J i‖^2 ≤ 3 := by
  have p := mul_pos (Schur.floor_pos ht) (Schur.history (r.history ht)).1
  refine (contraction_dual p.le _ (noise_bound r ht h) _).trans ?_
  rw [link_norm]
  exact Shell.scalar_bound L

theorem cross (i j : Wire L) :
    (Schur.floorMetric τ * β) * |⟪row J i,row J j⟫| ≤ 3 := by
  have p := mul_pos (Schur.floor_pos ht) (Schur.history (r.history ht)).1
  have e : |⟪row J i,row J j⟫| ≤ ‖row J i‖ * ‖row J j‖ := by
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) (row J i) (row J j)
  have b : |⟪row J i,row J j⟫| ≤ (‖row J i‖^2 + ‖row J j‖^2)/2 :=
    e.trans (by nlinarith [sq_nonneg (‖row J i‖-‖row J j‖)])
  refine (mul_le_mul_of_nonneg_left b p.le).trans ?_
  linarith only [variance r ht h i, variance r ht h j]

variable [MeasurableSpace E] [BorelSpace E]

theorem link_covariance (i j : Wire L) :
    (Schur.floorMetric τ * β) *
      |∫ z, tailField J z i * tailField J z j ∂stdGaussian E| ≤ 3 := by
  simp only [tailField_eq,gaussian_inner]
  exact cross r ht h i j

#print axioms tailField_eq
#print axioms variance
#print axioms cross
#print axioms link_covariance

end YMCS.Curvature.Block
