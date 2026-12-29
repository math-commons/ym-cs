import StripCutWordBandEventL2WilsonDispTwistBlockUpper
/-! One-point lower bounds yield a positive block probability by linearity alone. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Block
variable {k : ℤ}

variable {M : ℕ} {u s b : ℝ} {x : Plane.Base N} {o : Fin 2}
variable {μ : Measure (Links N)} [IsProbabilityMeasure μ]

lemma score_mean (h : ∀ y : Plane.Base N, 2*u ≤ response (μ.map (stripLoop y o d)) n) :
    (M:ℝ)*(2*u) ≤ ∫ X, blockScore x o d n M X ∂μ := by
  have b (i : ℕ) : Integrable (fun X => profile n (stripLoop (advance o i x) o d X)) μ :=
    ((profile_cont _).comp (strip_cont _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold blockScore
  rw [integral_finsetSum _ (fun i _ => b i)]
  rw [← show (∑ _i ∈ range M, 2*u) = (M:ℝ)*(2*u) by simp]
  refine sum_le_sum fun i _ => ?_
  have e := h (advance o i x)
  rw [response,integral_map (strip_cont _ _ _).measurable.aemeasurable
    (profile_cont _).aestronglyMeasurable] at e
  exact e

theorem lower (p : 0 < M) (b : 0 ≤ u)
    (h : ∀ y : Plane.Base N, 2*u ≤ response (μ.map (stripLoop y o d)) n) :
    u ≤ μ.real (event x o d n M u) := by
  let S := event x o d n M u
  have a : Integrable (S.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const _).indicator (event_meas x o d n M u)
  have l : Integrable (blockScore x o d n M) μ :=
    (score_cont _ _ _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have q : blockScore x o d n M ≤ (fun _ => (M:ℝ)*u) + fun X =>
      (M:ℝ)*S.indicator (fun _ => (1:ℝ)) X := by
    intro X
    rw [Pi.add_apply]
    by_cases t : X ∈ S
    · simp only [Set.indicator_of_mem t,mul_one]
      exact (score_bounds x o d n M X).2.trans (le_add_of_nonneg_left (by positivity))
    simp only [Set.indicator_of_notMem t,mul_zero,add_zero]
    exact le_of_not_ge t
  have e := (score_mean (M:=M) (x:=x) h).trans (integral_mono l
    ((integrable_const _).add (a.const_mul _)) q)
  simp only [Pi.add_apply] at e
  rw [integral_add (integrable_const _) (a.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul,integral_indicator (show MeasurableSet S from event_meas _ _ _ _ _ _),
    setIntegral_const,smul_eq_mul,mul_one] at e
  change u ≤ μ.real S
  exact le_of_mul_le_mul_left (by linarith only [e]) (by positivity : (0:ℝ) < M)

end Block

end Twist

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
