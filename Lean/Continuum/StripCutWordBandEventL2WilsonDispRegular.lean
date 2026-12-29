import StripCutWordBandEventL2WilsonDispEstimate
import StripCutWordBandEventL2WilsonDispSingle
/-! A finite local bound on the strip laws transfers to the same rate for the entire smeared observable. No density assumption on spacetime is made. -/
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
variable {μ₀ : Measure (Links N)} {ν₀ : SignedMeasure (Links N)}
variable [IsFiniteMeasure μ₀] {E : Finset (Plane.Edge N)}

def Comparable (μ : Measure SU) (n : ℕ) (K : ℝ) :=
  ∀ j : ℕ, 1 ≤ j → j ≤ n → μ.real (cap j 256) ≤ K * Torus.haar.real (cap j 256)

lemma compare_caps {μ : Measure SU} (p : 0 ≤ K) (h : Comparable μ n K) :
    CapBound μ n (K*(256:ℝ)^3) := by
  intro j a b
  have y : scale3 j * Torus.haar.real (cap j 256) ≤ (256:ℝ)^3 := by
    have q := cubic j (by norm_num : (0:ℝ) < 256)
    rw [show √(256:ℝ) = 16 by rw [show (256:ℝ) = 16^2 by norm_num,Real.sqrt_sq (by norm_num)]] at q
    norm_num [scale3] at q ⊢
    exact q
  refine (mul_le_mul_of_nonneg_left (h j a b) (scale3_nn _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left y p

theorem haar_profile (n : ℕ) :
    scale3 n * response Torus.haar n ≤ 2*(256:ℝ)^3 := by
  have y : Comparable Torus.haar n 1 := fun _ _ _ => by rw [one_mul]
  have h := compare_caps zero_le_one y
  rw [one_mul] at h
  exact estimate _ (by norm_num) h

def Region (μ₀ : Measure (Links N)) (r n : ℕ) (C : ℝ) :=
  ∀ x o d, r ≤ d → d ≤ 2*r →
    CapBound (μ₀.map (stripLoop x o d)) n C

omit [IsFiniteMeasure μ₀] in
theorem region_bound [IsProbabilityMeasure μ₀] {r : ℕ} (a : E.Nonempty)
    (p : 1 ≤ C) (h : Region μ₀ r E.card C) :
    scale3 E.card * damping μ₀ r E ≤ 2*C := by
  obtain ⟨x,o,d,u,v,q⟩ := single_strip (μ₀:=μ₀) r a
  haveI := Measure.isProbabilityMeasure_map (μ:=μ₀) (strip_cont x o d).measurable.aemeasurable
  exact (mul_le_mul_of_nonneg_left q (scale3_nn _)).trans (estimate _ p (h x o d u v))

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
