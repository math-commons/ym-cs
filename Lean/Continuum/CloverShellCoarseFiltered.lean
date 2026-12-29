import CloverShellCoarseLifted
/-! Restrict any chosen subset of the counts while retaining the whole moving sample filter. -/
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

def sparseNode (θ : ℝ) (D : Finset Axis) (X : Samples n) :=
  approach (fieldNode (R:=1)) X ⊓ Filter.principal {o : Observation 1 n |
    ∀ d ∈ D, powerStride θ o.grid ∣ (o.grid.sides d).val}

lemma sparse_le (θ : ℝ) (D : Finset Axis) (X : Samples n) :
    sparseNode θ D X ≤ approach fieldNode X := inf_le_left

lemma on_sparse {D : Finset Axis} (t : Tendsto Q F (sparseNode θ D X)) :
    ∀ᶠ q in F, ∀ d ∈ D, powerStride θ (Q q).grid ∣ ((Q q).grid.sides d).val :=
  tendsto_principal.mp (tendsto_inf.mp t).2

theorem insert_sparse {n₀ h : ℕ} {D : Finset Axis} (x : X ∈ separated n)
    (t : Tendsto Q F (sparseNode θ D X)) (y : ∀ q, Site (Q q).grid.sides)
    (s : SparseScale X.1 (powerStride θ) n₀ h) (j : ℕ) :
    Tendsto (fun q => insertRows (Q q) (y q) (jumpTo (powerStride θ) (Q q).grid j))
      F (sparseNode θ (insert 2 D) X) := by
  have g := t.mono_right (sparse_le _ _ _)
  refine tendsto_inf.mpr ⟨insert_limit x g y (jump_small ((grid_tends X).comp g) s j),
    tendsto_principal.mpr ?_⟩
  filter_upwards [on_sparse t] with q a
  intro d e
  let o := (Q q).grid
  let M := powerStride θ o
  change M ∣ ((stretch o (jumpTo (powerStride θ) o j)).sides d).val
  rw [stretch_len]
  by_cases r : d = 2
  · subst d
    rw [if_pos rfl]
    exact toMultiple_dvd (s.pos o) _ _
  rw [if_neg r,add_zero]
  exact a d ((mem_insert.mp e).resolve_left r)
end Unpaired

end YMCS.Marked.Shell
end
