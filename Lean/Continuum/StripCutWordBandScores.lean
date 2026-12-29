import StripCutWordBandCertificates
/-! A positive signed two-time signal is equivalent to a uniform variational profit from one matrix test per finite approximation. -/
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

def certified (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i r : ℕ) (κ : ℝ) (a t j : ℕ) :=
  earns (Torus.beta g (α (ψ t))) k j (U i (φ a) (ψ t))
    (reserve α R (L (φ a)-2*H i-4) (2*r) (ψ t)) (ticksAt α R 1 (ψ t)) r κ

def Certificate (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (κ : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ᶠ j in atTop, certified g k U H ψ φ i 0 κ a t j

lemma Scales.lower_score (w : Scales α R g L ψ φ)
    (h : Certificate g k U H₀ ψ φ i κ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, κ ≤ readout g k U H₀ ψ φ i 0 energy a t := by
  filter_upwards [h] with a b
  filter_upwards [b] with t e
  refine ge_of_tendsto (advanced_limit (w.beta t) k _ _ _ 0) ?_
  filter_upwards [e] with j y
  exact (earns_iff (w.beta t) k j _ _ 0 (positive_ticks _ _ _ _) κ).mp y

theorem Scales.certificate_iff (w : Scales α R g L ψ φ) :
    Survives g k U H₀ ψ φ energy ↔ ∃ i κ, 0 < κ ∧ Certificate g k U H₀ ψ φ i κ := by
  constructor
  · rintro ⟨i,κ,p,h⟩
    refine ⟨i,κ/2,half_pos p,?_⟩
    filter_upwards [h] with a b
    filter_upwards [b] with t e
    have l := advanced_limit (w.beta t) k (U i (φ a) (ψ t))
      (reserve α R (L (φ a)-2*H₀ i-4) (2*0) (ψ t)) (ticksAt α R 1 (ψ t)) 0
    filter_upwards [l.eventually (lt_mem_nhds ((half_lt_self p).trans_le e))] with j y
    exact (earns_iff (w.beta t) k j _ _ 0 (positive_ticks _ _ _ _) _).mpr y.le
  rintro ⟨i,κ,p,h⟩
  exact ⟨i,κ,p,w.lower_score h⟩

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
