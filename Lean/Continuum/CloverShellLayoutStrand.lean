import CloverShellLayoutOffsetHeat
/-! Control the actual signed expectation of any marked term on an injectively divided lattice. -/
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

variable {x : Fin n → Site N}

theorem spread_band (g : 0 < β) (q : SpreadRate β k n i N B) (h : 0 < i) (w : 0 < n)
    (p : Fin n → Label) (e : Divided i x) (a : Fin n → Choices β) :
    ‖expectation β k (strand p x a)‖ ≤ Real.exp (n*B - levelsOf a / 32) := by
  obtain ⟨b,v,u,m,l⟩ := e
  let f (j : Fin n) := pick β (p j) (a j)
  let y (j : Fin n) := carried (u j) (f j)
  have s (j : Fin n) (d : Axis) : block (radius n) d (y j) := by
    apply carry_block ((good_pick g (p j) h (a j)).1 d)
    have := (m j d).2.1
    have := exact_width n
    omega
  have z := grid_placement N (r:=radius n) (i:=i) (u:=y)
    (P:=lit β n i) (z:=fun j => heightAt (a j)) l w
    (fun j d => by rw [exact_width]; exact (m j d).2.2) s
    (fun j => lit_pick g (p j) h (a j) (u j) n)
  have d : strand p (fun j => x j+(b+pivot N)) a =
      sample N (together univ (distribute (radius n) v y)) :=
    funext fun U => (positioned m (exact_width n) f U).symm
  rw [← shift_strand β k p x a (b+pivot N),d]
  exact q _ _ w z

theorem separated_bands (k : ℤ) {X : Samples n} (h : X ∈ separated n) (w : 0 < n) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ o : Observation 1 n in approach fieldNode X,
      ∀ (p : Fin n → Label) (a : Fin n → Choices (beta 1 o.grid.a)),
        ‖expectation (beta 1 o.grid.a) k (strand p o.node a)‖ ≤ Real.exp (n*B-levelsOf a/32) := by
  obtain ⟨δ,t,u⟩ := divide h
  obtain ⟨C,c,v⟩ := spread_hot k h.1 t n
  refine ⟨C,c,?_⟩
  filter_upwards [u,(grid_tends X).eventually v] with o e q p a
  exact spread_band (beta_pos o.grid) q (blocks_pos δ _) w p e a

end Unpaired

end YMCS.Marked.Shell
end
