import CellCommute
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Chart
open Strip
variable {r j k : ℕ} {d e : Axis}

abbrev Perm := Equiv.Perm Axis
def rewire (p : Perm) (U : Input) : Input :=
  fun a => U (a.1 ∘ p.symm,p a.2)

def relabel (p : Perm) (f : Probe) : Probe :=
  f.pull (p := rewire p) (by unfold rewire; fun_prop)

lemma undo (p : Perm) (f : Probe) : relabel p.symm (relabel p f) = f := by
  apply same
  intro U
  have q : rewire p (rewire p.symm U) = U := by
    funext a
    simp [rewire, Function.comp_assoc]
  simp only [relabel,Mask.pull,q]

lemma block.rename {f : Probe} (h : block r d f) (p : Perm) :
    block r (p d) (relabel p f) := by
  intro U V a
  apply h
  intro x i s t
  apply a
  · simpa using s
  · simpa using t

lemma view_wire (p : Perm) (r j : ℕ) (b : Bool) (d : Axis) (U : Input) :
    rewire p (view r j b (p d) U) = view r j b d (rewire p U) := by
  funext a
  have w : atRow r j b (p d) (a.1 ∘ p.symm) (p a.2) =
      atRow r j b d a.1 a.2 ∘ p.symm := by
    funext i
    simp [atRow,Equiv.symm_apply_eq]
  simp only [view,rewire,w,p.injective.eq_iff]

theorem rename_expand (p : Perm) (r i : ℕ) (d : Axis) (f : Probe) :
    relabel p (expand r d i f) = expand r (p d) i (relabel p f) := by
  apply same
  intro U
  simp only [expand,relabel,Mask.pull,view_wire]

end Chart

end Bridge

end
end YMCS.Torus
