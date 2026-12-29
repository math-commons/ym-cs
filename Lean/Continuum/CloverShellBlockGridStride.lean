import CloverShellBlockGridOutput
/-! Allow any integer stride depending only on the spacing and admitting arbitrarily high cancellation. -/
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
variable {w : ℝ → ℕ}

def bySpacing (w : ℝ → ℕ) (q : Mesh 1) := w q.a

def Covers (w : ℝ → ℕ) :=
  ∀ n : ℕ, ∃ h, ∀ L, SparseScale L (bySpacing w) n (h+1)

def strideNode (w : ℝ → ℕ) (D : Finset Axis) (X : Samples n) :=
  approach (fieldNode (R:=1)) X ⊓ Filter.principal {o : Observation 1 n |
    ∀ d ∈ D, bySpacing w o.grid ∣ (o.grid.sides d).val}

lemma stride_le (w : ℝ → ℕ) (D : Finset Axis) (X : Samples n) :
    strideNode w D X ≤ approach fieldNode X := inf_le_left

lemma on_stride {D : Finset Axis} (t : Tendsto Q F (strideNode w D X)) :
    ∀ᶠ q in F, ∀ d ∈ D, bySpacing w (Q q).grid ∣ ((Q q).grid.sides d).val :=
  tendsto_principal.mp (tendsto_inf.mp t).2

theorem insert_stride {n₀ h : ℕ} {D : Finset Axis} (x : X ∈ separated n)
    (t : Tendsto Q F (strideNode w D X)) (y : ∀ q, Site (Q q).grid.sides)
    (s : SparseScale X.1 (bySpacing w) n₀ h) (j : ℕ) :
    Tendsto (fun q => insertRows (Q q) (y q) (jumpTo (bySpacing w) (Q q).grid j))
      F (strideNode w (insert 2 D) X) := by
  have g := t.mono_right (stride_le _ _ _)
  refine tendsto_inf.mpr ⟨insert_limit x g y (jump_small ((grid_tends X).comp g) s j),
    tendsto_principal.mpr ?_⟩
  filter_upwards [on_stride t] with q a
  intro d e
  let o := (Q q).grid
  let M := bySpacing w o
  change M ∣ ((stretch o (jumpTo (bySpacing w) o j)).sides d).val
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
