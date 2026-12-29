import StripCutWordBandEventL2WilsonDispHalving
/-! Strong induction bounds the smooth test with the same perimeter exponent as the cap estimates. Only finitely many probability bounds up to the current cutoff are needed. -/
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

def scale3 (n : ℕ) := (√(n:ℝ))^3

lemma scale3_nn (n : ℕ) : 0 ≤ scale3 n := by unfold scale3; positivity

lemma scale3_half (p : 2 ≤ n) : scale3 n ≤ 8 * scale3 (n/2) := by
  have e : (n:ℝ) ≤ 4 * ((n/2:ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 4*(n/2))
  have h : √(n:ℝ) ≤ 2 * √((n/2:ℕ):ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [e]
  have u := pow_le_pow_left₀ (by positivity) h 3
  rw [mul_pow] at u
  norm_num [scale3] at u ⊢
  exact u

def CapBound (μ : Measure SU) (n : ℕ) (C : ℝ) :=
  ∀ j : ℕ, 1 ≤ j → j ≤ n → scale3 j * μ.real (cap j 256) ≤ C

theorem estimate (μ : Measure SU) [IsProbabilityMeasure μ] (p : 1 ≤ C)
    (h : CapBound μ n C) : scale3 n * response μ n ≤ 2*C := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases v : 2 ≤ n
    · have a := ih (n/2) (by omega) (fun j u l => h j u (by omega))
      have b := mul_le_mul_of_nonneg_right (scale3_half v) (response_nn μ (n/2))
      have d := mul_le_mul_of_nonneg_left (halve μ n) (scale3_nn n)
      linarith only [a,b,d,h n (by omega) le_rfl]
    have q := response_le μ n
    interval_cases n <;> norm_num [scale3] <;> linarith only [q,p]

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
