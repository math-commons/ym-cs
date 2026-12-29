import CloverShellChargeTail
/-! Unreflected copies in width-eight cells. A translated seven-site footprint fits with space for its outgoing links. -/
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
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
open Torus.Vacuum.Forest.WilsonBall
variable {f : Probe} {C s : ℝ}
variable {j : ℕ} {d : Axis}
def strideEight (N : Shape) (d : Axis) (j : ℕ) : Site N := Pi.single d ((16*j:ℕ) : ZMod (N d).val)

lemma direct_copy (d : Axis) (j : ℕ) (U : Field N) :
    view 7 j false d (input U) = input (slide (strideEight N d j) U) := by
  funext x
  simp only [view,Bool.false_eq_true,false_and,if_false,input,slide]
  refine congrArg (fun y => U (y,x.2)) ?_
  change (fun l => (atRow 7 j false d x.1 x.2 l : ZMod (N l).val)) =
    (fun l => (x.1 l : ZMod (N l).val)) + strideEight N d j
  funext l
  by_cases p : l = d
  · subst l
    simp [atRow,strideEight]
    ring
  simp [atRow,strideEight,p]

lemma unroll (U : Field N) (h : (expand 7 d i f).f (input U) ≠ 0) (p : j < i) :
    f.f (input (slide (strideEight N d j) U)) ≠ 0 := by
  rw [← direct_copy]
  intro e
  exact h (prod_eq_zero (mem_range.mpr p) (by rw [e,zero_mul]))

def anchor (N : Shape) (y : Axis → Fin i) :=
  strideEight N 1 (y 1).val + strideEight N 0 (y 0).val + strideEight N 2 (y 2).val


end Unpaired

end YMCS.Marked.Shell
end
