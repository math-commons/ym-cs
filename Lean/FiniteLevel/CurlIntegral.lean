import CurlLaw
/-!
# Positive finite axial pair for the three-color real link Gaussian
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

def observable (L : ℕ+) (t : ℕ) (A : Config L) :=
    stress A (alongZ L t) * stress A 0

def reading (L : ℕ+) (t : ℕ) := (t:ℝ)^6 * ∫ A, observable L t A ∂law L

lemma continuous_pair (L : ℕ+) (t : ℕ) : Continuous (observable L t) :=
  (continuous_stress _).mul (continuous_stress _)

lemma pushed (L : ℕ+) (t : ℕ) (z : Noise L) :
    observable L t (link L z) = axialField L t z * axialField L 0 z := by
  have e : alongZ L 0 = 0 := by simp [alongZ]
  rw [observable,← e,stress_eq,stress_eq]

theorem law_integrable (L : ℕ+) (t : ℕ) : Integrable (observable L t) (law L) := by
  apply (integrable_map_measure (continuous_pair L t).aestronglyMeasurable
    (continuous_link L).aemeasurable).mpr
  simp only [Function.comp_def,pushed]
  exact moment_integrable L.prop _

theorem reading_eq (L : ℕ+) (t : ℕ) : reading L t = pair L t := by
  rw [reading,integrate (continuous_pair L t)]
  simp only [pushed,pair]

theorem reading_closed (a : 2 ≤ t) (b : t+2 ≤ L.val) :
    reading L t = 3 * magnitude L t ^ 2 := by
  rw [reading_eq]
  exact pair_eq a b

theorem reading_lower (e : L.val = 8*m*t) (a : 0 < m) (b : 2 ≤ t) :
    threshold ≤ reading L t := by
  rw [reading_eq]
  exact pair_lower e a b

#print axioms law_integrable
#print axioms reading_eq
#print axioms reading_closed
#print axioms reading_lower

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
