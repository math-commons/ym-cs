import StripCutWordBandFloor
/-! On the selected signed sequence, excitation is equivalent to uniform normalized transfer weight in some compact forward ratio band. -/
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

def Witness (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ) (ψ φ : ℕ → ℕ) :=
  ∃ i η κ, 0 < η ∧ η < 1/2 ∧ 0 < κ ∧ Persistent g k U H ψ φ i η κ

theorem Survey.witness (v : Survey g k U H₀ ψ φ A Nat.succ)
    (p : ∀ i, 0 < α i) (q : 0 < g)
    (a : ∀ s, T s (origin A 0) = origin A 0) :
    Excited A ↔ Witness g k U H₀ ψ φ := by
  constructor
  · intro h
    obtain ⟨j,u⟩ := A.spectral.detect (by norm_num : (0:ℝ) < 2) (excited_iff.mp h)
    rw [show (2:ℝ)*2=4 by norm_num] at u
    cases j with
    | zero =>
      have y := realize A 0 0 4 (by norm_num)
      have x := realize A 0 0 2 (by norm_num)
      norm_num only [NNReal.coe_ofNat,a] at y x
      rw [← y,← x] at u
      exact (lt_irrefl _ u).elim
    | succ i =>
      let y := (A.data 2 (i+1) (i+1)).re - (A.data 4 (i+1) (i+1)).re
      have z : 0 < y := sub_pos.mpr u
      let η := min (1/4) (y/12)
      have e : 0 < η := by unfold η; positivity
      have r : η ≤ 1/4 := min_le_left _ _
      refine ⟨i,η,y/2,e,by linarith only [r],half_pos z,v.catch p q e.le
        (by linarith only [r]) ?_⟩
      change y/2+3*η < y
      have c : η ≤ y/12 := min_le_right _ _
      linarith only [z,c]
  rintro ⟨i,η,κ,e,_,c,h⟩
  refine ⟨_,P_center (origin A (i+1)),?_⟩
  have u := v.lower p q e.le h
  have w : 0 < 4*(η^2*κ) := by positivity
  by_contra! a
  rw [le_antisymm a (norm_nonneg _)] at u
  nlinarith only [w,u]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
