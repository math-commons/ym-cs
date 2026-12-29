import StripCutWordBandEventBudget
/-! Cauchy inequality after subtracting an arbitrary comparison vector. Zero quadratic forms are allowed. -/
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

variable (H : Panel) (P Q U : WilsonSlice.Mat H.J) (m n : ℕ)

lemma cauchy :
    (pairing H m n P Q)^2 ≤ pairing H m n Q Q*pairing H m n P P := by
  have z := pairing_nn H Q m n
  have e : Tendsto (fun a : ℝ => (pairing H m n Q Q+a)*pairing H m n P P)
      (𝓝[>] 0) (𝓝 (pairing H m n Q Q*pairing H m n P P)) := by
    have t : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (t.const_add (pairing H m n Q Q)).mul_const (pairing H m n P P)
  apply ge_of_tendsto e
  filter_upwards [self_mem_nhdsWithin] with a h
  exact capped H P Q m n (add_pos_of_nonneg_of_pos z h) (le_add_of_nonneg_right (le_of_lt h))

theorem subtract (c : ℝ) {Z : ℝ} (z : 0 < Z) :
    (pairing H m n P Q / Z - c*(pairing H m n P U / Z))^2 ≤
      (pairing H m n Q Q / Z - 2*c*(pairing H m n Q U / Z) + c^2*(pairing H m n U U / Z)) *
        (pairing H m n P P / Z) := by
  have e := cauchy H P (Q-c • U) m n
  rw [pairing_sub,pairing_scale,pairing_sub,pairing_scale,
    pairing_symm H (Q-_) Q,pairing_symm H (Q-_) U,
    pairing_sub,pairing_sub,pairing_scale,pairing_scale,pairing_symm H U Q] at e
  field_simp
  linarith only [e]

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
