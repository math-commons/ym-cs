import StripCutWordBandUpperDecay
/-! A single-link signed upper test at large separations forces the full spectral gap with no loss of rate. -/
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

theorem Late.speed_exclude (y : Late g k U H₀ ψ φ A ι) (w : Scales α R g L ψ φ)
    (h : Decays g k U H₀ ψ φ speed m₀) : Exclusion g k U H₀ ψ φ (exp (-m₀)) := by
  intro i l v a b κ p
  have q := (exp_pos _).trans a
  obtain ⟨C,_,d⟩ := h i
  obtain ⟨r,z⟩ := pick_delay a (mul_pos (pow_pos (sub_pos.mpr b) 2) p) C
  rw [← mul_assoc] at z
  have e : step A.data (ι i) (2*r+1) ≤ C*exp (-m₀)^(2*r) := by
    obtain ⟨_,c,t⟩ := y.ahead i r
    refine le_of_tendsto c ?_
    filter_upwards [t,d r] with x u f
    refine le_of_tendsto u ?_
    filter_upwards [f] with j l
    exact (w.bounds k U H₀ i r x j).1.trans l.le
  exact y.small_of_bend w q b
    ((sub_le_self _ (step_decreases A (ι i) (2*r+1)).1).trans_lt (e.trans_lt z))

theorem Late.speed_gap (v : Late g k U H₀ ψ φ A Nat.succ) (w : Scales α R g L ψ φ)
    (a : ∀ s, T s (origin A 0) = origin A 0) (b : 0 < m₀) :
    Gap A m₀ ↔ Decays g k U H₀ ψ φ speed m₀ :=
  ⟨fun h => (v.decays w h).1,fun h => (v.gap w a b).mpr (v.speed_exclude w h)⟩

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
