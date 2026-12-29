import StripCutWordOSVacuum
/-! Adjoin the empty word to any countable list, then realize the list and a distinguished invariant unit vector simultaneously. -/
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

def addZero {X : Type} [Zero X] (d : ℕ → X) : ℕ → X
  | 0 => 0
  | n+1 => d n

def withUnit (U : ListWords α R L D) : ListWords α R L (addZero D)
  | 0 => fun _ _ => blank _ _ _
  | n+1 => U n

theorem construction (k : ℤ)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (r : 0 < R) (a : ∀ i, 0 < L i) (l : Tendsto L atTop atTop)
    (w : ∀ i, Width α R (D i) (H i)) (U : ListWords α R L D) :
    ∃ ψ φ C A, Unified g k (withUnit U) (addZero H) 0 ψ φ C A ∧
      ‖origin A 0‖ = 1 ∧ ∀ s, T s (origin A 0) = origin A 0 := by
  have v : ∀ n, Width α R (addZero D n) (addZero H n) := by
    rintro (_|n)
    · simpa [Width,addZero,duration] using (tendsto_nhds_of_tendsto_nhdsWithin z).div_const R
    exact w n
  obtain ⟨ψ,φ,C,A,h⟩ := actual_unified k p z q r a l v (withUnit U)
  exact ⟨ψ,φ,C,A,h,h.vacuum p q l (fun _ _ => rfl)⟩

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
