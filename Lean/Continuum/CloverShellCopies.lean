import CloverShellFlag
/-! Retain one orientation from each repeated pair, and locate all those unreflected copies explicitly on the torus. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open YMCS.StripPrice YMCS.StripPrice.Cut
open Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
open Torus.Bridge.Chart
variable {i r j : ℕ} {f : Probe}
open Torus.Vacuum Torus.Vacuum.Forest
variable {w : Field N → ℝ} {s T : ℝ} {d : Axis}

def jump (N : Shape) (d : Axis) (j : ℕ) : Site N := Pi.single d ((4*j:ℕ) : ZMod (N d).val)

lemma straight (d : Axis) (j : ℕ) (U : Field N) :
    view 1 j false d (input U) = input (slide (jump N d j) U) := by
  funext x
  simp only [view,Bool.false_eq_true,false_and,if_false,input,slide]
  refine congrArg (fun y => U (y,x.2)) ?_
  change (fun l => (atRow 1 j false d x.1 x.2 l : ZMod (N l).val)) =
    (fun l => (x.1 l : ZMod (N l).val)) + jump N d j
  funext l
  by_cases p : l = d
  · subst l
    simp [atRow,jump]
    ring
  simp [atRow,jump,p]

lemma inside_copy (U : Field N) (h : (expand 1 d i f).f (input U) ≠ 0) (p : j < i) :
    f.f (input (slide (jump N d j) U)) ≠ 0 := by
  rw [← straight]
  intro e
  exact h (prod_eq_zero (mem_range.mpr p) (by rw [e,zero_mul]))

def mark (N : Shape) (y : Axis → Fin i) :=
  jump N 1 (y 1).val + jump N 0 (y 0).val + jump N 2 (y 2).val

theorem filling (U : Field N) (h : (fill 1 i (flag d s)).f (input U) ≠ 0)
    (y : Axis → Fin i) : s < Vacuum.defect (face U (mark N y) (d+1) (d+2)) := by
  have w := inside_copy U h (y 2).isLt
  have v := inside_copy _ w (y 0).isLt
  have g := inside_copy _ v (y 1).isLt
  have m : addr (jump N 2 (y 2).val) (addr (jump N 0 (y 0).val)
      (addr (jump N 1 (y 1).val) 0)) = mark N y := by simp [addr,mark]
  simp only [flag,plate_input,face_slide,m] at g
  exact of_not_not fun t => g (if_neg t)

end YMCS.Marked.Shell
end
