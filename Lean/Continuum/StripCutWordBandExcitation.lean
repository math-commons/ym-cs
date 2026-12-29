import StripCutWordBandTranslate
/-! The rescaled one-step derivative and commutator square at physical separation two both detect exactly the positive-energy sector. -/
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

def Survives (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (f : Test) :=
  ∃ i κ, 0 < κ ∧ ∀ᶠ a in atTop, ∀ᶠ j in atTop, κ ≤ readout g k U H ψ φ i 0 f a j

theorem Late.detect (v : Late g k U H₀ ψ φ A Nat.succ) (w : Scales α R g L ψ φ)
    (a : ∀ s, T s (origin A 0) = origin A 0) (b : Excited A) :
    Survives g k U H₀ ψ φ speed := by
  obtain ⟨j,u⟩ := A.spectral.detect (by norm_num : (0:ℝ) < 2) (excited_iff.mp b)
  have c : 0 < step A.data j 1 := by
    have h := (step_decreases A j 1).2
    norm_num [Mixed.step] at h u ⊢
    linarith only [h,u]
  cases j with
  | zero => exact (c.ne (fixed_drop a 1).symm).elim
  | succ i =>
    obtain ⟨κ,h,q⟩ := (v.ahead i 0).positive.mp c
    refine ⟨i,κ,h,?_⟩
    filter_upwards [q] with x y
    filter_upwards [y] with t e
    exact e.trans (w.bounds k U H₀ i 0 x t).1

lemma Scales.squares (w : Scales α R g L ψ φ) (v : Survives g k U H₀ ψ φ speed) :
    Survives g k U H₀ ψ φ energy := by
  obtain ⟨i,κ,a,h⟩ := v
  refine ⟨i,κ^2,by positivity,?_⟩
  filter_upwards [h] with x y
  filter_upwards [y] with t e
  exact (pow_le_pow_left₀ a.le e 2).trans (w.bounds k U H₀ i 0 x t).2.2.1

lemma Late.lower_energy (v : Late g k U H₀ ψ φ A ι) (w : Scales α R g L ψ φ)
    (h : ∀ᶠ a in atTop, ∀ᶠ j in atTop, κ ≤ readout g k U H₀ ψ φ i 0 energy a j) :
    4*κ ≤ ‖center (origin A (ι i))‖^2 := by
  have q : κ ≤ step A.data (ι i) 0 - step A.data (ι i) 1 := by
    refine (v.smooth i 0).lower ?_
    filter_upwards [h] with x y
    filter_upwards [y] with t e
    exact e.trans (w.bounds k U H₀ i 0 x t).2.2.2.1
  refine le_trans ?_ (sharp_step A _)
  linarith only [q,(step_decreases A (ι i) 0).1]

theorem Late.energy_iff (v : Late g k U H₀ ψ φ A Nat.succ) (w : Scales α R g L ψ φ)
    (a : ∀ s, T s (origin A 0) = origin A 0) :
    (Excited A ↔ Survives g k U H₀ ψ φ speed) ∧
    (Excited A ↔ Survives g k U H₀ ψ φ energy) := by
  have l : Survives g k U H₀ ψ φ energy → Excited A := by
    rintro ⟨i,κ,h,q⟩
    refine ⟨_,P_center (origin A (i+1)),?_⟩
    have x := v.lower_energy w q
    by_contra! t
    rw [le_antisymm t (norm_nonneg _)] at x
    linarith
  exact ⟨⟨v.detect w a,l ∘ w.squares⟩,⟨w.squares ∘ v.detect w a,l⟩⟩

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
