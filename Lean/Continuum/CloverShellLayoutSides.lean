import CloverShellLayoutSignedTime
/-! Two transverse applications of the transfer inequality control a full time stack by a single filled cube. -/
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

def acrossCost (β : ℝ) (k : ℤ) (a b r i : ℕ) :=
  let u := span r i
  penalty β k a u u u + ((2*i:ℕ):ℝ) * penalty β k b u a u

theorem stack_to_board (p : 0 ≤ β) (k : ℤ) (h : 0 < i) (z : ∀ j, block r j f)
    (hm : span r i ≤ m) (hd : span r i ≤ d) :
    readout β k (dim (span r i) m d) (expand r 2 i f) ^ ((2*i)^2) ≤
      readout β k (board r i) (fill r i f) * Real.exp (acrossCost β k m d r i) := by
  have t := span_large r h
  have a := shorten_one p k h ((z 1).next (by decide : (2:Axis) ≠ 1) i) hd (t.trans hm) t
  have b := shorten_zero p k h (((z 0).next (by decide : (2:Axis) ≠ 0) i).next
    (by decide : (1:Axis) ≠ 0) i) hm t t
  rw [fill,Torus.Bridge.Chart.commute (by decide : (2:Axis) ≠ 0),
    Torus.Bridge.Chart.commute (by decide : (2:Axis) ≠ 1),sq]
  exact chain (readout_nn _ _ _ _) _ _ a b

end Unpaired

end YMCS.Marked.Shell
end
