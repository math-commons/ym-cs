import CloverShellCoarseMeanSignal
import CloverShellCoarseCriterion
/-! An exact first-condition equivalence using signed averages over consecutive time counts. -/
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

def AverageFirst (θ : ℝ) (l : ℕ) :=
  ∀ L ∈ sizes, ∃ z : ℝ,
    ∀ S A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L),
      rect_size S A E = L → ∀ j : ℕ,
        Tendsto (fun q => blockAvg (powerStride θ q) (meanSignal S A E l q) j)
          (approach thermalNode L) (𝓝 (z:ℂ))

theorem average_first_iff (l : ℕ) {θ : ℝ} (a : 0 ≤ θ) (b : θ < 1) :
    FirstEstimate l ↔ AverageFirst θ l := by
  obtain ⟨_,v⟩ := any_power a b 3
  constructor
  · intro g L y
    obtain ⟨z,u⟩ := g L y
    refine ⟨z,?_⟩
    intro S A E w
    rw [← w] at u
    exact average_of_near (v L).pos (fun _ e => mean_near S A E l (v L) u e)
  intro g L y
  obtain ⟨z,u⟩ := g L y
  refine ⟨z,full_of_counts y ?_⟩
  intro S A E w _ _ _
  have t := average_recovery (v L).pos (mean_flat S A E l (v L)) (u S A E w) (near_zero _)
  simp only [meanSignal,zero_add] at t
  exact t
end Unpaired

end YMCS.Marked.Shell
end
