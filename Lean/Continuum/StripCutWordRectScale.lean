import StripCutWordRectField
/-! Rectangles at fixed positive physical sizes on any positive mesh. Their time width tends to zero. -/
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
namespace Rectangle
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open scoped Classical
variable {N : Shape} {A B : ℕ} {g : ℝ} {k : ℤ}

open Reconstruct ObservationGrid
variable {α L W₀ W₁ : ℕ → ℝ}

def family (α : ℕ → ℝ) (R : ℝ) (L W₀ W₁ : ℕ → ℝ) :
    ListWords α R L (fun _ _ => 0) :=
  fun i l t => probe (ticksAt α R (L l) t) (ticksAt α R (L l) t)
    (ticksAt α R (W₀ i) t) (ticksAt α R (W₁ i) t)

lemma sides_limit (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (r : 0 < R) (a : 0 < x) (b : 0 < y) :
    Tendsto (fun i => (α i * ticksAt α R x i,α i * ticksAt α R y i)) atTop
      (𝓝 (x*R,y*R)) :=
  (round_side p z (mul_pos a r)).prodMk_nhds (round_side p z (mul_pos b r))

theorem realize_rectangles (k : ℤ) (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (r : 0 < R) (a : ∀ i, 0 < L i) (l : Tendsto L atTop atTop)
    (W₀ W₁ : ℕ → ℝ) :
    ∃ ψ φ A, Original g k (family α R L W₀ W₁) (fun _ => 0) ψ φ A ∧
      (Excited A ↔ Band.Witness g k (family α R L W₀ W₁) (fun _ => 0) ψ φ) ∧
      ∀ i η κ, 0 ≤ η → Band.Persistent g k (family α R L W₀ W₁) (fun _ => 0) ψ φ i η κ →
        4*(η^2*κ) ≤ ‖center (origin A (i+1))‖^2 := by
  have w : ∀ _ : ℕ, Width α R (fun _ => 0) 0 := fun _ => by
    simpa [Width,duration] using (tendsto_nhds_of_tendsto_nhdsWithin z).div_const R
  obtain ⟨ψ,φ,A,e,f,_,t⟩ := Band.actual_band k p z q r a l
    (D := fun _ _ => 0) (H₀ := fun _ => 0) w (family α R L W₀ W₁)
  exact ⟨ψ,φ,A,e,f,t⟩

end Rectangle

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
