import StripCutWordBandLinkTests
import StripCutWordBandRegular
/-! The same conclusions hold simultaneously for the selected gauge-invariant smeared rectangles. The positive estimates are separate inputs. -/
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

theorem rectangle_links (k : ℤ) (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (a : 0 < R) (v : ∀ i, 0 < L i) (l : Tendsto L atTop atTop)
    (X Y S : ℕ → ℝ) :
    let U := Rectangle.thick α R L X Y S
    ∃ ψ φ A, Original g k U (fun _ => 0) ψ φ A ∧
      LinkTests g k U (fun _ => 0) ψ φ A ∧
      (∀ i δ C, 0 < δ → MicroBounds g k U (fun _ => 0) ψ φ i δ C → Excited A) ∧
      ∀ m, 0 < m → ((Excited A ∧ Gap A m) ↔
        (∃ i κ, 0 < κ ∧ Flexible g k U (fun _ => 0) ψ φ i κ) ∧
          Decays g k U (fun _ => 0) ψ φ energy m) := by
  obtain ⟨ψ,φ,A,d,_⟩ := Rectangle.physical k p z q a v l X Y S
  have w : ∀ _ : ℕ, Width α R (fun _ => 0) 0 := fun _ => by
    simpa [Width,duration] using (tendsto_nhds_of_tendsto_nhdsWithin z).div_const R
  have e := link_tests d p z q a l w
  exact ⟨ψ,φ,A,d,e,fun _ _ _ => rectangle_b_one d p z q a l,
    fun m b => and_congr e.mixed (e.square m b)⟩

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
