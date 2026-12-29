import CloverShellCoarseFiltered
/-! Select the empty strips for every configuration, including repeated time projections and arbitrary lifts. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {X : Samples n} {Q : ι → Observation 1 n} {J : ι → ℕ} {θ : ℝ} {l : ℕ} {z : ℂ}

theorem choose_strips (x : X ∈ separated n) (t : Tendsto Q F (approach fieldNode X)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (y : ∀ q, Site (Q q).grid.sides) (v w : ι → Fin n → Index),
      ∀ᶠ q in F, Aligned (2*blocks δ (Q q).grid) (Q q).node (y q) (v q) (w q) := by
  obtain ⟨δ,u,a⟩ := spare_width x.1 n
  have h (q : ι) : ∃ (y : Site (Q q).grid.sides) (v w : Fin n → Index),
      (∀ d, (n+1)*reserve n (2*blocks δ (Q q).grid) ≤ ((Q q).grid.sides d).val) →
        Aligned (2*blocks δ (Q q).grid) (Q q).node y v w := by
    by_cases c : ∀ d, (n+1)*reserve n (2*blocks δ (Q q).grid) ≤ ((Q q).grid.sides d).val
    · obtain ⟨y,v,w,r⟩ := aligned_exists (Q q).node c
      exact ⟨y,v,w,fun _ => r⟩
    exact ⟨0,0,0,fun p => (c p).elim⟩
  choose y v w g using h
  exact ⟨δ,u,y,v,w,(((grid_tends X).comp t).eventually a).mono fun q r => g q r⟩
end Unpaired

end YMCS.Marked.Shell
end
