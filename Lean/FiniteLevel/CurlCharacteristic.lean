import CurlQuotientLaw
/-!
# Recognition by inverse plaquette energy, without a gauge or a choice of flat representative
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

variable {μ : Measure (Config L)}

def MaxwellTests (μ : Measure (Config L)) :=
    ∀ F : Probe L, onCurls F →
      (∫ A, F A ∂μ) = 0 ∧
      ∃ B : Config L, (∀ A, form A B = F A) ∧ (∫ A, F A * F A ∂μ) = F B

theorem law_tests (L : ℕ+) : MaxwellTests (law L) := by
  intro F h
  refine ⟨?_,dual F,represent h,probe_moment F F⟩
  rw [F.integral_comp_id_comm IsGaussian.integrable_id,law_mean,map_zero]

lemma MaxwellTests.second (u : MaxwellTests μ) {F : Probe L} (h : onCurls F) :
    (∫ A, F A * F A ∂μ) = ∫ A, F A * F A ∂law L := by
  obtain ⟨B,v,w⟩ := (u F h).2
  exact w.trans (inverse_pair h h v).symm

theorem MaxwellTests.character [IsGaussian μ] (u : MaxwellTests μ) {F : Probe L}
    (h : onCurls F) : charFunDual μ F = charFunDual (law L) F := by
  have e (ν : Measure (Config L)) [IsGaussian ν] (g : MaxwellTests ν) :
      charFunDual ν F = Complex.exp (0 - ((∫ A, F A * F A ∂ν : ℝ):ℂ)/2) := by
    rw [IsGaussian.charFunDual_eq',covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
    have a := (g _ h).1
    have b := (F.integral_comp_id_comm IsGaussian.integrable_id).symm.trans a
    simp only [id_eq,b,Complex.ofReal_zero,zero_mul,covariance,a,sub_zero]
  rw [e μ u,e (law L) (law_tests L),u.second h]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

theorem MaxwellTests.equal [IsGaussian μ] (u : MaxwellTests μ) (H : Config L →L[ℝ] E)
    (g : ∀ A, flat A → H A = 0) :
    μ.map H = (law L).map H := by
  apply Measure.ext_of_charFunDual
  funext F
  rw [charFunDual_map,charFunDual_map]
  exact u.character (F:=F.comp H) (fun A h => by rw [ContinuousLinearMap.comp_apply,g A h,map_zero])

#print axioms law_tests
#print axioms MaxwellTests.second
#print axioms MaxwellTests.character
#print axioms MaxwellTests.equal

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
