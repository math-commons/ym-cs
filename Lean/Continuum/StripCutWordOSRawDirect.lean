import StripCutWordOSRawRead
/-! All original diagonal readings converge on the very selectors of the common Hilbert space. No auxiliary extraction is required. -/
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

def Nested {X : Type} [TopologicalSpace X] (f : ℕ → ℕ → X) (x : X) :=
  ∃ y : ℕ → X, Tendsto y atTop (𝓝 x) ∧ ∀ᶠ a in atTop, Tendsto (f a) atTop (𝓝 (y a))

def rawSample (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (b : ℝ) (a n : ℕ) : ℂ :=
  sampled g k (alone (U i)) (H i) (φ a) b (ψ n) 0 0

def Direct (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (A : Law) :=
  ∀ i b, 0 < b → Nested (rawSample g k U H ψ φ i b) (A.data b i i)

theorem Unified.direct (v : Unified g k X₀ H μ ψ φ C₀ A)
    (p : ∀ j, 0 < α j) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (r : 0 < R) (l : Tendsto L atTop atTop)
    (w : ∀ j, Width α R (D j) (H j)) : Direct g k X₀ H ψ φ A := by
  intro i b u
  obtain ⟨Z,y,j,_⟩ := v.windows i
  rw [v.entry i i i le_rfl le_rfl b u]
  refine ⟨_,j.outer b u i i,?_⟩
  have a := l.comp v.volume.tendsto_atTop
  filter_upwards [a.eventually (eventually_gt_atTop (b+2*height H i)),
    a.eventually (eventually_gt_atTop (b+2*H i))] with n c f
  have c₁ : b < L (φ n)-2*height H i := lt_sub_iff_add_lt.mpr c
  have f₁ : b < L (φ n)-2*H i := lt_sub_iff_add_lt.mpr f
  cases i with
  | zero => exact j.inner (φ n) b u c₁ 0 0
  | succ i =>
    have d : Width α R (fun t => D (i+1) t + depth D i t) (height H (i+1)) := by
      rw [show (fun t => D (i+1) t + depth D i t) = depth D (i+1) by
        funext t; exact add_comm _ _]
      exact window_width z w _
    exact sample_unpadded (last_local (U := window X₀ i) (v := X₀ (i+1)) (n := i)
      (y (φ n))) p z q r v.mesh (w (i+1)) d u c₁ f₁ 0 0

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
