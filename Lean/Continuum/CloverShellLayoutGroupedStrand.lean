import CloverShellLayoutGroupedRate
/-! All signed clover strands, including coincident points and intersecting stencils. -/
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

theorem group_band (g : 0 < β) (q : GroupRate β k n i N B) (h : 0 < i) (w : 0 < n)
    (p : Fin n → Label) (e : ∀ d, (n+1)*reserve n i ≤ (N d).val) (a : Fin n → Choices β) :
    ‖expectation β k (strand p x a)‖ ≤ Real.exp (n*B - levelsOf a / n / 32) := by
  obtain ⟨b,v,u,m⟩ := aligned_exists x e
  let f (j : Fin n) := pick β (p j) (a j)
  let y (j : Fin n) := carried (u j) (f j)
  have s (j : Fin n) (d : Axis) : block (radius n) d (y j) := by
    apply carry_block ((good_pick g (p j) h (a j)).1 d)
    have := (m j d).2.1
    have := exact_width n
    omega
  have z := grid_group N (v:=v) (r:=radius n) (i:=i) (u:=y)
    (P:=manyLit β n i) (z:=fun j => heightAt (a j)/n) w
    (fun j d => by rw [exact_width]; exact (m j d).2.2) s
    (fun _ a₀ => hit_peak g w a₀ (fun j => nonnegative_height (a j))
      (fun j => lit_pick g (p j) h (a j) (u j) n))
  have d : strand p (fun j => x j+(b+pivot N)) a =
      sample N (together univ (distribute (radius n) v y)) :=
    funext fun U => (positioned m (exact_width n) f U).symm
  rw [← shift_strand β k p x a (b+pivot N),d]
  rw [← sum_div] at z
  exact q _ _ w z
end Unpaired

end YMCS.Marked.Shell
end
