import CurlForce
/-!
# Inverse Maxwell covariance on the full curl quotient of the real periodic link space
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open ProbabilityTheory
open scoped RealInnerProductSpace
variable {v w : Rows} {c d : Color} {t u : ℕ}

open Torus
variable {L : ℕ+}

variable {a b : Axis} {x : Point L}

variable {y : Point L} {r : Grid L}

abbrev Probe (L : ℕ+) := StrongDual ℝ (Config L)
def onCurls (F : Probe L) := ∀ A, flat A → F A = 0

def source (F : Probe L) : Noise L :=
    (InnerProductSpace.toDual ℝ (Noise L)).symm (F.comp (produce L))

lemma projected (F : Probe L) (z : Noise L) :
    F (link L z) = ⟪source F,z⟫ := by
  rw [source,InnerProductSpace.toDual_symm_apply]
  rfl

lemma continuous_maxwell (y : Point L) (b : Axis) (d : Color) :
    Continuous (fun A : Config L => maxwell (A d) y b) := by
  unfold maxwell face
  fun_prop

lemma measurable_pair (F : Probe L) (y : Point L) (b : Axis) (d : Color) :
    Continuous (fun A : Config L => F A * maxwell (A d) y b) :=
  F.continuous.mul (continuous_maxwell y b d)

lemma force_integrable (F : Probe L) (y : Point L) (b : Axis) (d : Color) :
    Integrable (fun A : Config L => F A * maxwell (A d) y b) (law L) := by
  apply (integrable_map_measure (measurable_pair F y b d).aestronglyMeasurable
    (continuous_link L).aemeasurable).mpr
  simp only [Function.comp_def,projected,force_link]
  exact gaussian_integrable _ _

lemma force_mean (F : Probe L) (y : Point L) (b : Axis) (d : Color) :
    ∫ A, F A * maxwell (A d) y b ∂law L = F (link L (force y b d)) := by
  rw [integrate (measurable_pair F y b d)]
  simp only [projected,force_link]
  exact gaussian_inner _ _

theorem inverse_maxwell {F : Probe L} (h : onCurls F) (y : Point L) (b : Axis) (d : Color) :
    ∫ A, F A * maxwell (A d) y b ∂law L = F (kick y b d) := by
  have e := h _ (force_flat y b d)
  rw [map_sub] at e
  exact (force_mean F y b d).trans (sub_eq_zero.mp e)

#print axioms projected
#print axioms force_integrable
#print axioms force_mean
#print axioms inverse_maxwell

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
