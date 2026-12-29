import CurlSliceLaw
/-!
# A Gaussian readout with redundant noise and gauge directions
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

variable {X Y : Type*} {q : X → X → ℝ} {p : Y → Y → ℝ}
variable {E H G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]

def Same (q : X → X → ℝ) (x y : X) : Prop := ∀ u, q u x = q u y

lemma Same.refl (q : X → X → ℝ) (x : X) : Same q x x := fun _ => rfl

lemma Same.symm {x y : X} (a : Same q x y) : Same q y x := fun u => (a u).symm

lemma Same.trans {x y z : X} (a : Same q x y) (b : Same q y z) : Same q x z :=
  fun u => (a u).trans (b u)

/-- Every physical source has an energy-preserving lift with its correct adjoint.
    The map may discard some of the noise. -/
def Readout (q : X → X → ℝ) (A : E → X) : Prop :=
  ∀ x, ∃ v, Same q (A v) x ∧ ∀ z, q (A z) x = ⟪v,z⟫

theorem readout_of_slice {A : E → X}
    (cover : ∀ x, ∃ z, Same q (A z) x)
    (orth : ∀ v w, q (A v) (A w) = ⟪v,w⟫) : Readout q A := by
  intro x
  obtain ⟨v,h⟩ := cover x
  refine ⟨v,h,fun z => ?_⟩
  rw [← h (A z),orth,real_inner_comm]

theorem Readout.energy {A : E → X} (a : Readout q A) (x : X)
    (symm : ∀ u v, q u v = q v u) :
    ∃ v, Same q (A v) x ∧ q x x = ‖v‖^2 ∧ ∀ z, q (A z) x = ⟪v,z⟫ := by
  obtain ⟨v,t,h⟩ := a x
  refine ⟨v,t,?_,h⟩
  rw [← t x,symm,h,real_inner_self_eq_norm_sq]

/-- An orthogonal separation of the old Gaussian noise and a fresh block. -/
structure Split (G E H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] where
  low : G → E
  high : G → H
  covers : ∀ v h, ∃ z, low z = v ∧ high z = h
  inner : ∀ v w, ⟪v,w⟫ = ⟪low v,low w⟫ + ⟪high v,high w⟫

theorem Readout.pad {A : E → X} (a : Readout q A) (s : Split G E H) :
    Readout q (fun z => A (s.low z)) := by
  intro x
  obtain ⟨v,t,h⟩ := a x
  obtain ⟨w,hw,hh⟩ := s.covers v 0
  refine ⟨w,by simpa only [hw] using t,fun z => ?_⟩
  rw [h,s.inner,hw,hh,inner_zero_left,add_zero]

#print axioms Same.refl
#print axioms Same.symm
#print axioms Same.trans
#print axioms readout_of_slice
#print axioms Readout.energy
#print axioms Readout.pad

end YMCS.Curvature.Block
