import StripCutWordOSUnified
/-! Direct criterion on the actual signed nested windows and the simultaneous transfer formula for all mixed entries. -/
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

variable {U₀ : ListWords α R L D}

theorem Unified.signal (v : Unified g k U₀ H μ ψ φ C₀ A) (l : Tendsto L atTop atTop) :
    Excited A ↔ ∃ n, Signal g k (window U₀ n) (height H n) (fun _ => ψ) φ := by
  rw [v.nontrivial]
  refine exists_congr fun n => ?_
  obtain ⟨_,_,e,_⟩ := v.windows n
  exact excited_iff.trans (e.signal l)

theorem Unified.triples (v : Unified g k U₀ H μ ψ φ C₀ A)
    (l : Tendsto L atTop atTop) (p : 0 < m) :
    Gap A m ↔ ∀ n, Triples g k (window U₀ n) (height H n) (fun _ => ψ) φ m := by
  rw [v.common]
  refine forall_congr' fun n => ?_
  obtain ⟨_,_,e,_⟩ := v.windows n
  exact gap_iff.trans (e.three_iff l p)

theorem Unified.matrix (v : Unified g k U₀ H μ ψ φ C₀ A)
    {i j n : ℕ} (u : i ≤ n) (a : j ≤ n) (s : ℝ≥0) (p : 0 < (s:ℝ)) :
    ∃ Z : ℕ → ℝ → Mixed.Table,
      (∀ t, Local g k (window U₀ n) (height H n) t ψ (Z t)) ∧
      Tendsto (fun t => Z (φ t) s i j) atTop (𝓝 ⟪origin A i,T s (origin A j)⟫_ℂ) := by
  obtain ⟨Z,x,e,_⟩ := v.windows n
  rw [realize A i j s p,v.entry n i j u a _ p]
  exact ⟨Z,x,e.outer _ p _ _⟩

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
