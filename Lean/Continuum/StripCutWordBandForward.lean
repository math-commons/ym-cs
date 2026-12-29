import StripCutWordBandVanish
/-! After the reverse estimate the excitation test can use the positive part of the damped logarithmic moment alone. -/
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

def forwardMass (H : Panel) (P : Mat H.J) (d m n s : ℕ) :=
  total H P m n s (fun a b => max 0 (slope a b)) / den H d m n s

lemma split_mass (H : Panel) (P : Mat H.J) (d m n s : ℕ) :
    forwardMass H P d m n s = drift H P d m n s + reverseMass H P d m n s := by
  rw [forwardMass,drift,reverseMass,← add_div]
  congr 1
  simp only [total,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_add,backward]
  congr 1
  generalize slope _ _ = x
  rcases le_total 0 x with p|p
  · rw [max_eq_right p,max_eq_left (neg_nonpos.mpr p),add_zero]
  rw [max_eq_left p,max_eq_right (neg_nonneg.mpr p),add_neg_cancel]

def Forward (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H₀ : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (κ : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ᶠ j in atTop, ∀ (H : Panel) (P : Mat H.J),
    Frame (Torus.beta g (α (ψ t))) k j (U i (φ a) (ψ t)) H P →
    κ ≤ forwardMass H P (D i (ψ t)) (ticksAt α R (L (φ a)-2*H₀ i-4) (ψ t)-1)
      (ticksAt α R 1 (ψ t)-1) (ticksAt α R 1 (ψ t))

theorem Scales.forward (w : Scales α R g L ψ φ)
    (h : Forward g k U H₀ ψ φ i κ) (p : 0 < ε) :
    PositiveFirst g k U H₀ ψ φ i (κ-ε) := by
  filter_upwards [h,w.reverse_vanish (k := k) U H₀ i p] with a u t
  filter_upwards [u,t] with b c f
  filter_upwards [c] with j v
  intro H P e
  have y := v H P e
  rw [split_mass] at y
  exact sub_le_iff_le_add.mpr (y.trans (add_le_add_right (f j H P e).le _))

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
