import SignedFiveCountTail
/-! Pick a growing degree below any prescribed divergent budget. -/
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

open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}
variable {s t : ℝ} {f : Comparison.Test M} {x : Site M}
variable {τ : ℝ}
variable {n : ℕ} {B u : ℝ} {y : Fin m → Site M} {P : Fin m → Comparison.Test M}
variable {A : Fin n → Field (Cells.fine l M) → ℂ} {z : Fin n → Site (Cells.fine l M)}
variable {q : Mesh 1} {j : ℕ}

theorem growing_degree {ι : Type*} {g : Filter ι} {b : ι → ℕ} (h : Tendsto b g atTop)
    {Good : ℕ → ι → Prop} (u : ∀ d, ∀ᶠ i in g, Good d i) :
    ∃ v : ι → ℕ, Tendsto v g atTop ∧ (∀ i, v i ≤ b i) ∧ ∀ᶠ i in g, Good (v i) i := by
  let S (i : ι) := (range (b i+1)).filter (fun d => Good d i)
  let v (i : ι) := if p : (S i).Nonempty then (S i).max' p else 0
  have mem (i : ι) (p : (S i).Nonempty) : v i ∈ S i := by
    rw [show v i = (S i).max' p by simp [v,p]]
    exact max'_mem _ _
  have yes (d : ℕ) : ∀ᶠ i in g, d ∈ S i := by
    filter_upwards [h.eventually (eventually_ge_atTop d),u d] with i a t
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le a),t⟩
  refine ⟨v,tendsto_atTop.mpr fun d => ?_,fun i => ?_,?_⟩
  · filter_upwards [yes d] with i t
    have a : (S i).Nonempty := ⟨d,t⟩
    rw [show v i = (S i).max' a by simp [v,a]]
    exact le_max' _ _ t
  · by_cases a : (S i).Nonempty
    · exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem i a)).1)
    simp [v,a]
  filter_upwards [yes 0] with i t
  exact (mem_filter.mp (mem i ⟨0,t⟩)).2

end YMCS.Marked.Shell.LocalPhase
end
