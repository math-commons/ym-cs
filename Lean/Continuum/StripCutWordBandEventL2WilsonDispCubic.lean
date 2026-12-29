import StripCutWordBandEventL2WilsonDispVolume
/-! Haar probability of a half-trace deficit at most B/n is bounded by an explicit constant times (B/n) to the power three halves. -/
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

lemma sizes {B : ℝ} (p : 0 < B) (h : 8*√B ≤ √(n:ℝ)) :
    ∃ m : ℕ, 32*B*(m:ℝ)^2 < n ∧ √(n:ℝ) ≤ 16*√B*m := by
  have z : 0 < 8*√B := by positivity
  let a := √(n:ℝ)/(8*√B)
  let m := ⌊a⌋₊
  have u : (m:ℝ) ≤ a := Nat.floor_le (by unfold a; positivity)
  have v : a < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have w : 1 ≤ m := Nat.le_floor (by simpa [a] using (one_le_div z).mpr h)
  have y : (1:ℝ) ≤ m := by exact_mod_cast w
  have b := (le_div_iff₀ z).mp u
  have g := (div_lt_iff₀ z).mp v
  have t := pow_le_pow_left₀ (by positivity) b 2
  rw [mul_pow,mul_pow,Real.sq_sqrt p.le,Real.sq_sqrt (Nat.cast_nonneg _)] at t
  have k : 0 < (m:ℝ) := zero_lt_one.trans_le y
  refine ⟨m,?_,?_⟩
  · linarith only [t,show 0 < B*(m:ℝ)^2 by positivity]
  linarith only [g,mul_le_mul_of_nonneg_right y (Real.sqrt_nonneg B)]

theorem cubic (n : ℕ) {B : ℝ} (p : 0 < B) :
    (√(n:ℝ))^3 * Torus.haar.real (cap n B) ≤ (16*√B)^3 := by
  by_cases h : 8*√B ≤ √(n:ℝ)
  · obtain ⟨m,a,b⟩ := sizes p h
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b 3)
      measureReal_nonneg).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (grid_bound a)
  refine (mul_le_of_le_one_right (by positivity) (haar_le_one n B)).trans ?_
  exact pow_le_pow_left₀ (by positivity) (by linarith only [h,Real.sqrt_nonneg B]) 3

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
