import CloverShellSmoothPrice
import CloverShellLayoutGroupedStrand
/-! Reflections and periodically sewn probes commute on different coordinate axes. -/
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

lemma cross_view {e d : Axis} (h : e ≠ d) (r i j : ℕ) (b c : Bool) (U : Input) :
    view r i b e (view r j c d U) = view r j c d (view r i b e U) := by
  funext z
  have w : atRow r j c d (atRow r i b e z.1 z.2) z.2 =
      atRow r i b e (atRow r j c d z.1 z.2) z.2 := by
    funext l
    by_cases x : l = e
    · subst l; simp [atRow,h]
    simp [atRow,x]
  simp only [view,w]
  split <;> split <;> rfl

lemma cross_expand {e d : Axis} (h : e ≠ d) (r i : ℕ) (f : Probe) :
    expand r e i (expand r d i f) = expand r d i (expand r e i f) := by
  apply same
  intro U
  simp only [expand,← prod_mul_distrib,cross_view h]
  rw [Finset.prod_comm]
  refine prod_congr rfl fun j _ => prod_congr rfl fun k _ => ?_
  ring

lemma fill_cross (r i : ℕ) (f : Probe) :
    expand r 0 i (expand r 1 i (expand r 2 i f)) = fill r i f := by
  rw [cross_expand (by decide : (1:Axis) ≠ 2),cross_expand (by decide : (0:Axis) ≠ 2)]
  rfl
end Unpaired

end YMCS.Marked.Shell
end
