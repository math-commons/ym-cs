import CurlSpace
/-!
# Gaussian probability law of real link configurations on the periodic cube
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

abbrev Config (L : ℕ+) := Color → Links L ℝ

def produce (L : ℕ+) : Noise L →L[ℝ] Config L :=
    ContinuousLinearMap.pi fun c => ContinuousLinearMap.pi fun x =>
      ContinuousLinearMap.pi fun a => (innerSL ℝ).flip (linkVector L c x a)

lemma produce_eq (L : ℕ+) : ⇑(produce L) = link L := rfl

lemma continuous_link (L : ℕ+) : Continuous (link L) := (produce L).continuous

def law (L : ℕ+) := (stdGaussian (Noise L)).map (link L)

instance gaussian_law (L : ℕ+) : IsGaussian (law L) :=
  (IsGaussian.hasGaussianLaw_id.map (produce L)).isGaussian_map

lemma continuous_stress (x : Point L) : Continuous (fun A : Config L => stress A x) := by
  unfold stress magnetic leaves face
  fun_prop

lemma integrate {f : Config L → ℝ} (h : Continuous f) :
    ∫ A, f A ∂law L = ∫ z, f (link L z) ∂stdGaussian (Noise L) :=
  integral_map (continuous_link L).aemeasurable h.aestronglyMeasurable

lemma law_mean (L : ℕ+) : ∫ A, A ∂law L = 0 := by
  unfold law
  rw [integral_map (continuous_link L).aemeasurable (by fun_prop)]
  change ∫ z, produce L z ∂stdGaussian (Noise L) = _
  rw [(produce L).integral_comp_id_comm IsGaussian.integrable_id,integral_id_stdGaussian,
    map_zero]

theorem law_single (L : ℕ+) (t : ℕ) : ∫ A, stress A (alongZ L t) ∂law L = 0 := by
  rw [integrate (continuous_stress _)]
  simp only [stress_eq]
  exact mean_zero L.prop t

#print axioms produce_eq
#print axioms gaussian_law
#print axioms continuous_stress
#print axioms law_mean
#print axioms law_single

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
