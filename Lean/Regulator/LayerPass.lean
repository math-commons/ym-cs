import IdleNorm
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

structure Leg (l : ℕ+) (M : Shape) where
  i : Axis
  j : Axis
  k : Axis
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  r : ℕ
  t : ℕ
  rmax : r ≤ l.val
  tmax : t ≤ l.val
  D : Kernel (fine l M)
  idle : ∃ f, D = screen f
  active : ∀ V : Field (fine l M), Commute D (kernel V i) ∧
    Commute D (kernel V j^r) ∧ Commute D (kernel V k^t)

namespace Leg
variable (z : Leg l M)

def pivot := layer l M z.i
def longitudinal := kernel U z.i
def wide := 1-kernel U z.j ^ z.r-kernel U z.k ^ z.t

def beginOp := 1 + (z.D*z.pivot)*(z.wide U - z.longitudinal U ^ l.val)
def endOp := 1 + z.D*(z.wide U - z.longitudinal U)
def atTime (u : ℝ) := pad z.D (interp z.pivot (z.longitudinal U) (z.wide U) u)

lemma projection : Cut z.pivot := layer_cut _ _ _

lemma idle_cut : Cut z.D := by
  obtain ⟨f,w⟩ := z.idle
  rw [w]
  exact screen_cut _

lemma nested : Commute z.D z.pivot := by
  obtain ⟨f,w⟩ := z.idle
  rw [w,pivot,layer,keep]
  exact screens _ _

lemma commutes : Commute z.D (z.wide U) :=
  ((Commute.one_right _).sub_right (z.active U).2.1).sub_right (z.active U).2.2

lemma first : (z.atTime U 0).det = (z.beginOp U).det := by
  rw [atTime,interp,zero_smul,add_zero]
  exact (layer_cycle U z.i).pad_det z.projection z.idle_cut (z.active U).1 z.nested
    (transverse U z.ij z.ik z.r z.t)

lemma last : z.atTime U 1 = z.endOp U := by
  rw [atTime,alternate,one_smul,add_sub_cancel,one_mul,pad,endOp]
  congr 2
  abel

end Leg
end
end YMCS.Torus.WilsonFree.Layers
