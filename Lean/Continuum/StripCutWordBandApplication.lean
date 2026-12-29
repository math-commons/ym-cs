import StripCutWordBandCriterion
/-! Specialize the matched-box band criterion to the single Hilbert construction and original words with the adjoined unit. -/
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

theorem survey (a : Original g k U H₀ ψ φ A)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (r : 0 < R) (l : Tendsto L atTop atTop)
    (w : ∀ i, Width α R (D i) (H₀ i)) : Survey g k U H₀ ψ φ A Nat.succ := by
  obtain ⟨C,v⟩ := a.unified
  have b : ∀ n, Width α R (addZero D n) (addZero H₀ n) := by
    rintro (_|n)
    · simpa [Width,addZero,duration] using (tendsto_nhds_of_tendsto_nhdsWithin z).div_const R
    exact w n
  exact fun i x y u => common_box v p z q r l b (i+1) x y u

theorem actual_band (k : ℤ)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (r : 0 < R) (a : ∀ i, 0 < L i) (l : Tendsto L atTop atTop)
    (w : ∀ i, Width α R (D i) (H₀ i)) (U : ListWords α R L D) :
    ∃ ψ φ A, Original g k U H₀ ψ φ A ∧
      (Excited A ↔ Witness g k U H₀ ψ φ) ∧
      (RawSignal g k U H₀ ψ φ ↔ Witness g k U H₀ ψ φ) ∧
      ∀ i η κ, 0 ≤ η → Persistent g k U H₀ ψ φ i η κ →
        4*(η^2*κ) ≤ ‖center (origin A (i+1))‖^2 := by
  obtain ⟨ψ,φ,A,d⟩ := original k p z q r a l w U
  have s := survey d p z q r l w
  have u := s.witness p q d.invariant.2
  exact ⟨ψ,φ,A,d,u,d.signal.symm.trans u,fun _ _ _ e h => s.lower p q e h⟩

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
