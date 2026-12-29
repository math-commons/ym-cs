import CloverShellCoarseCarry
/-! Track original insertion sites and integer lifts while extending a free interval on the torus. -/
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
variable {X : Samples n} {o₀ : Observation 1 n} {y : Site o₀.grid.sides} {v w : Fin n → Index}

def insertRows (o : Observation 1 n) (y : Site o.grid.sides) (j : ℕ) : Observation 1 n :=
  ⟨stretch o.grid j,fun r => movePoint o.grid (o.node r) y j,o.turns⟩

def liftShift (q : Mesh 1) (y : Site q.sides) (j : ℕ) : Site (stretch q j).sides :=
  fun d => ((y d).val:ℕ)

theorem still_aligned (e : Aligned i o₀.node y v w) (j : ℕ) :
    Aligned i (insertRows o₀ y j).node (liftShift o₀.grid y j) v w := by
  intro k d
  obtain ⟨a,b,c⟩ := e k d
  refine ⟨?_,b,?_⟩
  · refine displaced_sum (o₀.node k d) (y d) (increment j d) a ?_
    rw [Nat.mul_add,mul_one] at c
    omega
  change width n*(v k d+1)+2*i < ((stretch o₀.grid j).sides d).val
  rw [stretch_len]
  omega

theorem shifted_bounds (o : Observation 1 n) (y : Site o.grid.sides) (j : ℕ)
    (k : Fin n) (d : Axis) :
    (o.node k d).val ≤ ((insertRows o y j).node k d).val ∧
    ((insertRows o y j).node k d).val ≤ (o.node k d).val+j := by
  simp only [insertRows,movePoint_val]
  have a := displaced_bounds (o.node k d) (y d) (increment j d)
  have b : increment j d ≤ j := by unfold increment; split <;> omega
  omega
end Unpaired

end YMCS.Marked.Shell
end
