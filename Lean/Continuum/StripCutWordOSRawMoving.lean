import StripCutWordOSRawOriginal
/-! The same diagonal law controls arbitrary moving free arcs at the original width. This permits several separations on a literally identical box. -/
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
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

variable {D : ℕ → ℕ → ℕ} {H : ℕ → ℝ} {W₁ : ∀ j, Families α R L (D j)}


variable {A : Law} {m : ℝ}
variable {C₀ : ℕ → Law} {X₀ : ListWords α R L D}
variable {e : ℕ → ℕ} {h' : ℝ} {i : ℕ}

theorem Unified.moving (v : Unified g k X₀ H μ ψ φ C₀ A)
    (p : ∀ j, 0 < α j) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (r : 0 < R) (l : Tendsto L atTop atTop) (w : ∀ j, Width α R (D j) (H j))
    (i : ℕ) (u : 0 < b) (M N : ℕ → ℕ → ℕ)
    (e : ∀ᶠ a in atTop, Tendsto (fun j => duration α R j (M a j)) atTop
      (𝓝 (L a-2*H i-b)))
    (f : ∀ᶠ a in atTop, Tendsto (fun j => duration α R j (N a j)) atTop (𝓝 b)) :
    Nested (fun a t => entryWord (Torus.beta g (α (ψ t))) k (X₀ i (φ a) (ψ t))
      (X₀ i (φ a) (ψ t)) (M (φ a) (ψ t)) (N (φ a) (ψ t))) (A.data b i i) := by
  obtain ⟨Z,y,j,_⟩ := v.windows i
  rw [v.entry i i i le_rfl le_rfl b u]
  refine ⟨_,j.outer b u i i,?_⟩
  have a := l.comp v.volume.tendsto_atTop
  filter_upwards [a.eventually (eventually_gt_atTop (b+2*height H i)),
    v.volume.tendsto_atTop.eventually e,v.volume.tendsto_atTop.eventually f] with n c h₁ h₂
  have c₁ : b < L (φ n)-2*height H i := lt_sub_iff_add_lt.mpr c
  cases i with
  | zero => exact (y (φ n)).read b u c₁ _ _ h₁ h₂ 0 0
  | succ i =>
    have d : Width α R (fun t => D (i+1) t + depth D i t) (height H (i+1)) := by
      rw [show (fun t => D (i+1) t + depth D i t) = depth D (i+1) by
        funext t; exact add_comm _ _]
      exact window_width z w _
    exact read_unpadded (last_local (U := window X₀ i) (v := X₀ (i+1)) (n := i)
      (y (φ n))) p q r v.mesh (w (i+1)) d u c₁ h₁ h₂ 0 0

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
