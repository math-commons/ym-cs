import LayerRange
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

open Cells
variable {l : ℕ+} {M : Shape} {i j : Axis}

variable {k : Axis} (U : Field (fine l M))


lemma around (i : Axis) : Commute (layer l M i) (kernel U i ^ l.val) :=
  (layer_cycle U i).seam

lemma idle_identity (N : Shape) : ∃ f, (1 : Kernel N) = screen f := by
  refine ⟨fun _ => True,?_⟩
  ext a b
  by_cases e : a = b <;> simp [e,screen,Matrix.one_apply]

def axisX (l : ℕ+) (M : Shape) : Leg l M where
  i := 0
  j := 1
  k := 2
  ij := by decide
  ik := by decide
  jk := by decide
  r := 1
  t := 1
  rmax := l.property
  tmax := l.property
  D := 1
  idle := idle_identity _
  active _ := ⟨Commute.one_left _,Commute.one_left _,Commute.one_left _⟩

def axisY (l : ℕ+) (M : Shape) : Leg l M where
  i := 1
  j := 0
  k := 2
  ij := by decide
  ik := by decide
  jk := by decide
  r := l.val
  t := 1
  rmax := le_rfl
  tmax := l.property
  D := layer l M 0
  idle := ⟨fun x => phase l M 0 x = 0,rfl⟩
  active V := ⟨layer_side V (by decide),around V _,(layer_side V (by decide)).pow_right _⟩

def axisZ (l : ℕ+) (M : Shape) : Leg l M where
  i := 2
  j := 0
  k := 1
  ij := by decide
  ik := by decide
  jk := by decide
  r := l.val
  t := l.val
  rmax := le_rfl
  tmax := le_rfl
  D := layer l M 0 * layer l M 1
  idle := ⟨_,screen_times (fun x => phase l M 0 x = 0) (fun x => phase l M 1 x = 0)⟩
  active V := ⟨(layer_side V (by decide)).mul_left (layer_side V (by decide)),
    (around V _).mul_left ((layer_side V (by decide)).pow_right _),
    ((layer_side V (by decide)).pow_right _).mul_left (around V _)⟩
end
end YMCS.Torus.WilsonFree.Layers
