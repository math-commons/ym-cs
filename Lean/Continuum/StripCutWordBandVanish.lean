import StripCutWordBandReverse
/-! The reverse contribution vanishes uniformly in degree after choosing large volume then fine mesh, without a gap or spectral assumption. -/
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

theorem Scales.reverse_vanish (w : Scales α R g L ψ φ)
    (U : ListWords α R L D) (H₀ : ℕ → ℝ) (i : ℕ) (z : 0 < ε) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ j (H : Panel) (P : Mat H.J),
    Frame (Torus.beta g (α (ψ t))) k j (U i (φ a) (ψ t)) H P →
    reverseMass H P (D i (ψ t)) (ticksAt α R (L (φ a)-2*H₀ i-4) (ψ t)-1)
      (ticksAt α R 1 (ψ t)-1) (ticksAt α R 1 (ψ t)) < ε := by
  obtain ⟨r,b⟩ := exists_nat_gt (1/ε)
  have p : 0 < (r:ℝ) := (one_div_pos.mpr z).trans b
  rw [div_lt_iff₀ z] at b
  filter_upwards [w.room (H₀ i) r] with a c
  filter_upwards [c] with t h
  intro j H P f
  rw [h]
  exact lt_of_mul_lt_mul_left ((f.reverse (w.beta t) _ _ _ r).trans_lt b) p.le

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
