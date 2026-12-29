import CloverShellCoarseInsert
/-! The grouped signal agrees with a signed centered product on each original or extended mesh. -/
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

def meanProduct (β : ℝ) (k : ℤ) (N : Shape) (p : Fin n → Label) (v w : Fin n → Index) :=
  expectation β k (shifted β p (inBoxes N v w) (fun i => target β k (p i) (0 : Site N)))

theorem aligned_read (e : Aligned i o₀.node y v w) (l : ℕ) (p : Fin n → Label) :
    localRead l p o₀ =
      boxSignal o₀.grid l v w p (o₀.grid.sides 2).val := by
  have t : plateAt (beta 1 o₀.grid.a) l (o₀.grid.sides 0).val (o₀.grid.sides 1).val
      v w p (o₀.grid.sides 2).val =
      meanProduct (beta 1 o₀.grid.a) l o₀.grid.sides p v w := by
    change meanProduct _ _ (dim (o₀.grid.sides 2).val (o₀.grid.sides 0).val
      (o₀.grid.sides 1).val) _ _ _ = _
    rw [identity_dim]
  rw [← array_local,array_raw,avg_div,boxSignal,boxProducts,t]
  unfold meanProduct rawArray
  rw [boxes_equal e]
  have u : centerList l o₀.grid p o₀.node =
      fun i => target (beta 1 o₀.grid.a) l (p i) (0 : Site o₀.grid.sides) :=
    funext fun i => target_const _ _ _ _ _
  rw [u,same_expectation (slide_law (y+pivot o₀.grid.sides)) (fun U => density_slide _ U _ _)
    _ (shifted_cont _ _ _ _)]
  simp only [shifted,Y_slide]
  rfl

theorem inserted_read (e : Aligned i o₀.node y v w) (j l : ℕ) (p : Fin n → Label) :
    localRead l p (insertRows o₀ y j) =
      boxSignal o₀.grid l v w p (j+(o₀.grid.sides 2).val) := by
  rw [aligned_read (still_aligned e j)]
  change boxSignal (stretch o₀.grid j) _ _ _ _ ((stretch o₀.grid j).sides 2).val = _
  rw [stretch_signal,stretch_len,if_pos rfl,Nat.add_comm j]
end Unpaired

end YMCS.Marked.Shell
end
