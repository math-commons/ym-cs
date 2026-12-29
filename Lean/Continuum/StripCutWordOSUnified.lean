import StripCutWordOSCoherence
import StripCutWordOSAssembly
/-! One Hilbert realization for all the probe words, with mixed correlations determined by any window containing the two labels. -/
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

structure Unified (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ) (μ : ℝ)
    (ψ φ : ℕ → ℕ) (C : ℕ → Law) (A : Law) : Prop where
  mesh : StrictMono ψ
  volume : StrictMono φ
  windows : Windows g k U H μ ψ φ C
  bounded : ∀ i, ‖origin A i‖ ≤ 1
  entry : ∀ n i j, i ≤ n → j ≤ n → ∀ b : ℝ, 0 < b → A.data b i j = (C n).data b i j
  base_gap : Gap A (μ/2)
  nontrivial : Excited A ↔ ∃ n, Excited (C n)
  common : ∀ m, Gap A m ↔ ∀ n, Gap (C n) m

theorem unify (j : Realized g k R μ)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (r : 0 < R) (a : ∀ i, 0 < L i) (l : Tendsto L atTop atTop)
    (w : ∀ i, Width α R (D i) (H i)) (U : ListWords α R L D) :
    ∃ ψ φ C A, Unified g k U H μ ψ φ C A := by
  obtain ⟨ψ,φ,C,s,t,y⟩ := select_windows j p z a l w U
  have c := y.consistent p z q r l w
  have v (n : ℕ) : Spectral (C n).data μ := by
    obtain ⟨_,_,e,_⟩ := y n
    exact e.spectral
  refine ⟨ψ,φ,C,assemble c v,s,t,y,fun i => ?_,fun _ _ _ a b _ p => c.entry p a b,
    (assembly_gap c v).mpr (fun n => ?_),assembly_excited c v,fun _ => assembly_gap c v⟩
  · obtain ⟨_,_,_,u,_⟩ := y i
    rw [← include_origin c v i i le_rfl,Link.norm_eq]
    exact u i
  obtain ⟨_,_,_,_,b⟩ := y n
  exact b

theorem actual_unified (k : ℤ)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0))
    (q : 0 < g) (r : 0 < R) (a : ∀ i, 0 < L i) (l : Tendsto L atTop atTop)
    (w : ∀ i, Width α R (D i) (H i)) (U : ListWords α R L D) :
    ∃ ψ φ C A, Unified g k U H 0 ψ φ C A :=
  unify (actual_spaces k q r) p z q r a l w U

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
