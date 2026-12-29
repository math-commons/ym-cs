import StripCutWordBandScores
/-! The dual estimate is equivalent to the operator rate. Witnesses may depend on every cutoff index and on the transfer frame. -/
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

def Caps (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (m : ℝ) :=
  ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ᶠ j in atTop,
    ¬ certified g k U H ψ φ i r (C*exp (-m)^(2*r)) a t j

theorem Scales.cap_iff (w : Scales α R g L ψ φ) :
    Decays g k U H₀ ψ φ energy m₀ ↔ Caps g k U H₀ ψ φ m₀ := by
  constructor
  · intro e i
    obtain ⟨C,p,u⟩ := e i
    refine ⟨C,p,fun r => ?_⟩
    filter_upwards [u r] with a b
    filter_upwards [b] with t f
    have l := advanced_limit (w.beta t) k (U i (φ a) (ψ t))
      (reserve α R (L (φ a)-2*H₀ i-4) (2*r) (ψ t)) (ticksAt α R 1 (ψ t)) r
    filter_upwards [l.eventually (gt_mem_nhds f)] with j y
    exact fun h => y.not_ge ((earns_iff (w.beta t) k j _ _ r (positive_ticks _ _ _ _) _).mp h)
  intro e i
  obtain ⟨C,p,u⟩ := e i
  refine ⟨C+1,by positivity,fun r => ?_⟩
  filter_upwards [u r] with a b
  filter_upwards [b] with t f
  have l := advanced_limit (w.beta t) k (U i (φ a) (ψ t))
    (reserve α R (L (φ a)-2*H₀ i-4) (2*r) (ψ t)) (ticksAt α R 1 (ψ t)) r
  refine lt_of_le_of_lt (le_of_tendsto l ?_) (mul_lt_mul_of_pos_right
    (show C < C+1 by linarith) (pow_pos (exp_pos _) _))
  filter_upwards [f] with j v
  exact le_of_not_ge fun h => v ((earns_iff (w.beta t) k j _ _ r (positive_ticks _ _ _ _) _).mpr h)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
