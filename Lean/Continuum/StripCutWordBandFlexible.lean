import StripCutWordBandAdaptive
/-! The comparison word may be optimized at every signed cutoff. The original label stays fixed. -/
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

def Flexible (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (κ : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∃ V, κ ≤ |mixedSpeed g k U H ψ φ i 0 a t V|

lemma Scales.flexible (w : Scales α R g L ψ φ)
    (p : 0 ≤ κ) (q : Flexible g k U H₀ ψ φ i κ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, κ^2 ≤ readout g k U H₀ ψ φ i 0 energy a t := by
  filter_upwards [q,w.cross k U H₀ i 0] with a y f
  filter_upwards [y,f] with t e l
  obtain ⟨V,u⟩ := e
  have h := pow_le_pow_left₀ p u 2
  rw [sq_abs] at h
  exact h.trans (l V)

theorem Late.flexible (v : Late g k U H₀ ψ φ A Nat.succ) (w : Scales α R g L ψ φ)
    (a : ∀ s, T s (origin A 0) = origin A 0) :
    Excited A ↔ ∃ i κ, 0 < κ ∧ Flexible g k U H₀ ψ φ i κ := by
  constructor
  · intro h
    obtain ⟨i,c,p,q⟩ := v.detect w a h
    refine ⟨i,c,p,?_⟩
    filter_upwards [q] with x b
    filter_upwards [b] with t e
    exact ⟨U i (φ x) (ψ t),e.trans (le_abs_self _)⟩
  rintro ⟨i,c,p,q⟩
  exact (v.energy_iff w a).2.mpr ⟨i,c^2,by positivity,w.flexible p.le q⟩

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
