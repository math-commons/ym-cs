import CloverShellOpTrace
/-! Concatenating two occupied regions of arbitrary length, including a possible intervening empty region. -/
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
open Torus.Bridge Torus.Bridge.Strip
variable {m d j s : ℕ} {f g₀ : Probe}

def advance (s : ℕ) (x : Index) : Index := fun d => if d = 2 then s + x d else x d
def later (s : ℕ) (U : Input) : Input := fun z => U (advance s z.1,z.2)
def follow (m : ℕ) (f g : Probe) := f.mul (g.pull (p:=later (m+1)) (by unfold later; fun_prop))

lemma follow_block (a : block m 2 f) (b : block d 2 g₀) :
    block (m+1+d) 2 (follow m f g₀) := by
  intro U V e
  have t : f.f U = f.f V := a U V fun x i p q => e x i (by omega) fun _ => by omega
  have w : g₀.f (later (m+1) U) = g₀.f (later (m+1) V) := by
    apply b
    intro x i p q
    apply e (advance (m+1) x) i
    · simp only [advance,if_true]; omega
    intro h
    have := q h
    simp only [advance,if_true]
    omega
  exact congrArg₂ (· * ·) t w

lemma cropped (t : StripAt N n) (s : ℕ) (a : block m 2 f) :
    (Chart.probe N m f).f (crop m t s) = f.f (later s (tape N t)) := by
  apply a
  intro x i p q
  cases i using Fin.lastCases
  · have v : Fin.last 2 = (2:Axis) := rfl
    have b := q v
    rw [v,later,tape_time,tape_time,read_eq _ _ b]
    simp [crop,ground,advance]
  · rename_i i
    rw [later,tape_space,tape_space,read_eq _ _ (show x 2 < m+1 by omega)]
    simp [crop,ground,advance]

lemma equal_mask {X : Type} [MeasurableSpace X] {p q : Mask X}
    (a : ∀ x, p.f x = q.f x) : p = q := by
  cases p
  cases q
  congr
  exact funext a

lemma follow_probe (N : Shape) (a : block m 2 f) (b : block d 2 g₀) :
    Chart.probe N (m+1+d) (follow m f g₀) =
      Strip.concat (show m+1+d = m+1+d from rfl) (Chart.probe N m f) (Chart.probe N d g₀) := by
  apply equal_mask
  intro t
  rw [concat_eq,match_left,match_right,cropped _ _ a,cropped _ _ b]
  have e : later 0 (tape N t) = tape N t := by
    funext z
    have u : advance 0 z.1 = z.1 := by funext l; simp [advance]
    simp only [later,u]
  rw [e]
  rfl

end Unpaired

end YMCS.Marked.Shell
end
