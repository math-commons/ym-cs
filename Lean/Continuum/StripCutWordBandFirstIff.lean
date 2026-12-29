import StripCutWordBandFirst
import StripCutWordRectPhysical
/-! A single logarithmic moment test and the compact interval test apply on the exact same selectors to every bounded list, including the smeared rectangles. -/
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

theorem first_iff (d : Original g k U H₀ ψ φ A)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0)) (q : 0 < g)
    (a : 0 < R) (l : Tendsto L atTop atTop) (w : ∀ i, Width α R (D i) (H₀ i)) :
    Excited A ↔ ∃ i κ, 0 < κ ∧ PositiveFirst g k U H₀ ψ φ i κ := by
  have v := survey d p z q a l w
  constructor
  · intro e
    obtain ⟨j,u⟩ := A.spectral.detect (by norm_num : (0:ℝ) < 2) (excited_iff.mp e)
    have c : 0 < step A.data j 1 := by
      have b := (step_decreases A j 1).2
      norm_num [Mixed.step] at b u ⊢
      linarith only [b,u]
    cases j with
    | zero => exact (c.ne (fixed_drop d.invariant.2 1).symm).elim
    | succ i => exact ⟨i,v.first p q c⟩
  rintro ⟨i,κ,b,h⟩
  refine ⟨_,P_center (origin A (i+1)),?_⟩
  have r := v.fsum p q h
  by_contra! t
  rw [le_antisymm t (norm_nonneg _)] at r
  nlinarith only [r,b]

theorem rectangles_iff {X Y S : ℕ → ℝ}
    (d : Original g k (Rectangle.thick α R L X Y S) (fun _ => 0) ψ φ A)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (a : 0 < R) (l : Tendsto L atTop atTop) :
    Excited A ↔ ∃ i κ, 0 < κ ∧
      PositiveFirst g k (Rectangle.thick α R L X Y S) (fun _ => 0) ψ φ i κ := by
  refine first_iff d p z q a l fun _ => ?_
  simpa [Width,duration] using (tendsto_nhds_of_tendsto_nhdsWithin z).div_const R

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
