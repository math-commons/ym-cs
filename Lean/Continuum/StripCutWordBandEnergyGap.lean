import StripCutWordBandEnergyTiny
/-! Decay of a single nonnegative second difference at the requested rate forces the full operator estimate. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {C₀ : ℕ → Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ}

variable {m₀ : ℝ}

theorem Scales.energy_exclude (w : Scales α R g L ψ φ)
    (h : Decays g k U H₀ ψ φ energy m₀) : Exclusion g k U H₀ ψ φ (exp (-m₀)) := by
  intro i l v a b κ p
  have q := (exp_pos _).trans a
  obtain ⟨C,_,d⟩ := h i
  obtain ⟨r,z⟩ := pick_delay a (mul_pos (pow_pos (sub_pos.mpr b) 2) p) C
  rw [← mul_assoc] at z
  filter_upwards [w.room (H₀ i) (2*r),d r] with x u f
  filter_upwards [u,f] with t j e
  rw [j]
  exact energy_tiny (w.beta t) q b (positive_ticks _ _ _ _) (e.trans z)

theorem Late.energy_gap (v : Late g k U H₀ ψ φ A Nat.succ) (w : Scales α R g L ψ φ)
    (a : ∀ s, T s (origin A 0) = origin A 0) (b : 0 < m₀) :
    Gap A m₀ ↔ Decays g k U H₀ ψ φ energy m₀ :=
  ⟨fun h => (v.decays w h).2,fun h => (v.gap w a b).mpr (w.energy_exclude h)⟩

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
