import StripCutWordBandGap
/-! An exact two-part criterion on the same finite transfer matrices at the original widths, with no independent infinite-volume condition. -/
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

theorem diagnosis (k : ℤ) (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (g₀ : 0 < g) (a : 0 < R) (v : ∀ i, 0 < L i) (l : Tendsto L atTop atTop)
    (w : ∀ j, Width α R (D j) (H₀ j)) (U : ListWords α R L D) :
    ∃ ψ φ A, Original g k U H₀ ψ φ A ∧
      (Excited A ↔ Witness g k U H₀ ψ φ) ∧
      (∀ m : ℝ, 0 < m → (Gap A m ↔ Exclusion g k U H₀ ψ φ (exp (-m)))) ∧
      (∀ m : ℝ, 0 < m → (RawTriples g k U H₀ ψ φ m ↔ Exclusion g k U H₀ ψ φ (exp (-m)))) ∧
      ∀ i η κ, 0 ≤ η → Persistent g k U H₀ ψ φ i η κ →
        4*(η^2*κ) ≤ ‖center (origin A (i+1))‖^2 := by
  obtain ⟨ψ,φ,A,d,e,_,b⟩ := actual_band k p z g₀ a v l w U
  have y := fun {m : ℝ} (u : 0 < m) => gap_original d p z g₀ a l w u
  exact ⟨ψ,φ,A,d,e,fun _ u => y u,fun m u => (d.triples m u).symm.trans (y u),b⟩

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
