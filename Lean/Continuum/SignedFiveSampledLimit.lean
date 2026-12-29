import SignedFiveSampledTests
import SignedFiveDiagBound
import SignedFiveWordBound
/-! The original target is equivalent to convergence on the discrete coupling grid. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

theorem diag_sample_iff (k : ℤ) (l : L ∈ sizes) (z : ℂ) :
    Tendsto (oneDiag k 0) (approach thermalNode L) (𝓝 z) ↔
    Tendsto (oneDiag k 0) (sampledAt (approach thermalNode L) id) (𝓝 z) := by
  refine ⟨fun a => a.mono_left (sampled_le _ _),fun a => ?_⟩
  exact ((diag_bound k l).recover tendsto_id (sampled_diag a)).congr
    (fun q => (diag_read k q).symm)

theorem word_sample_iff (k : ℤ) (p : Fin n → Label) (l : X.1 ∈ sizes) (z : ℂ) :
    Tendsto (localRead k p) (approach fieldNode X) (𝓝 z) ↔
    Tendsto (localRead k p) (sampledAt (approach fieldNode X) Observation.grid) (𝓝 z) := by
  refine ⟨fun a => a.mono_left (sampled_le _ _),fun a => ?_⟩
  exact ((word_bound k p l).recover (grid_tends X) (sampled_words a)).congr
    (fun o => (curve_read k p o).symm)

def SampledFirst (k : ℤ) :=
  ∀ L ∈ sizes, ∃ z, Tendsto (oneDiag k 0) (sampledAt (approach thermalNode L) id) (𝓝 z)

def SampledProducts (k : ℤ) :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n, ∃ z,
    Tendsto (localRead k p) (sampledAt (approach fieldNode X) Observation.grid) (𝓝 z)

theorem sampled_criterion (k : ℤ) {g R : ℝ} (hg : 0 < g) (hr : 0 < R) :
    FixedTorusLimit g k R ↔ SampledFirst k.natAbs ∧ SampledProducts k.natAbs := by
  rw [reduced_abs k hg hr,← real_iff]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro L l
      exact (a L l).imp fun _ => (diag_sample_iff _ l _).mp
    intro n u p X e
    exact (b n u p X e).imp fun _ => (word_sample_iff _ p e.1 _).mp
  rintro ⟨a,b⟩
  constructor
  · intro L l
    exact (a L l).imp fun _ => (diag_sample_iff _ l _).mpr
  intro n u p X e
  exact (b n u p X e).imp fun _ => (word_sample_iff _ p e.1 _).mpr

end YMCS.Marked.Shell.LocalPhase
end
