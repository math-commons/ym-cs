import StripCutWordOSRawUnit
/-! The actual unpadded two-time and sporadic triple tests on the original probe list characterize the two Hilbert conclusions, including after adjoining the unit. -/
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

structure Original (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (A : Law) : Prop where
  unified : ∃ C, Unified g k (withUnit U) (addZero H) 0 ψ φ C A
  invariant : ‖origin A 0‖ = 1 ∧ ∀ s, T s (origin A 0) = origin A 0
  diagonal : ∀ i b, 0 < b → Nested (rawSample g k U H ψ φ i b) (A.data b (i+1) (i+1))
  lower : ∀ i δ, (∀ᶠ a in atTop, ∀ᶠ t in atTop, δ ≤ rawStep g k U H ψ φ i 0 a t) →
    4*δ ≤ ‖center (origin A (i+1))‖^2
  signal : Excited A ↔ RawSignal g k U H ψ φ
  triples : ∀ m, 0 < m → (Gap A m ↔ RawTriples g k U H ψ φ m)

theorem original (k : ℤ)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (r : 0 < R) (a : ∀ i, 0 < L i) (l : Tendsto L atTop atTop)
    (w : ∀ i, Width α R (D i) (H i)) (U : ListWords α R L D) :
    ∃ ψ φ A, Original g k U H ψ φ A := by
  have v : ∀ n, Width α R (addZero D n) (addZero H n) := by
    rintro (_|n)
    · simpa [Width,addZero,duration] using (tendsto_nhds_of_tendsto_nhdsWithin z).div_const R
    exact w n
  obtain ⟨ψ,φ,C,A,h,f⟩ := construction k p z q r a l w U
  have u := h.direct p z q r l v
  exact ⟨ψ,φ,A,⟨C,h⟩,f,fun i b e => u (i+1) b e,
    fun i _ t => u.lower (i := i+1) t,u.signal.trans (drop_head p q),
    fun _ e => (u.criterion e).trans (triples_head p q)⟩

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
