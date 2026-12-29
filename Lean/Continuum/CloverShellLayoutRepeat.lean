import CloverShellLayoutIdentity
/-! Direct copies every two cell widths witness a volume-proportional energetic cost on the terminal board. -/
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
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
open Torus.Vacuum.Forest.WilsonBall
variable {e : Axis}

def displacement (r : ℕ) (N : Shape) (e : Axis) (j : ℕ) : Site N :=
  Pi.single e (span r j : ZMod (N e).val)

lemma view_direct (r : ℕ) (e : Axis) (j : ℕ) (U : Field N) :
    view r j false e (input U) = input (slide (displacement r N e j) U) := by
  funext x
  simp only [view,Bool.false_eq_true,false_and,if_false,input,slide]
  refine congrArg (fun y => U (y,x.2)) ?_
  change (fun l => (atRow r j false e x.1 x.2 l : ZMod (N l).val)) =
    (fun l => (x.1 l : ZMod (N l).val)) + displacement r N e j
  funext l
  by_cases p : l = e
  · subst l
    simp [atRow,displacement,span,add_comm]
  simp [atRow,displacement,p]

lemma open_copy (U : Field N) (h : (expand r e i f).f (input U) ≠ 0) (p : j < i) :
    f.f (input (slide (displacement r N e j) U)) ≠ 0 := by
  rw [← view_direct]
  intro z
  exact h (prod_eq_zero (mem_range.mpr p) (by rw [z,zero_mul]))

def repeatSite (r : ℕ) (N : Shape) (y : Axis → Fin i) :=
  displacement r N 1 (y 1).val + displacement r N 0 (y 0).val + displacement r N 2 (y 2).val

lemma repeat_axis (y : Axis → Fin i) (e : Axis) :
    repeatSite r N y e = (span r (y e).val : ZMod (N e).val) := by
  fin_cases e <;> simp [repeatSite,displacement] <;> rfl

end Unpaired

end YMCS.Marked.Shell
end
