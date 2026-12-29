import CellClifford
import CellHaar
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Rigid
open WilsonFree
variable {N M : Shape}

def turn (p : Order) (N : Shape) : Site (N ∘ p) ≃ Site N :=
  Equiv.piCongrLeft (fun i => ZMod (N i).val) p

def sites (p : Order) (N : Shape) : State (N ∘ p) ≃ State N :=
  Equiv.prodCongr (turn p N) (Equiv.refl _)

variable (p : Order)

lemma look (x : Site (N ∘ p)) (i : Axis) :
    turn p N x (p i) = x i :=
  Equiv.piCongrLeft_apply_apply (fun j => ZMod (N j).val) p x i

lemma advance (x : Site (N ∘ p)) (i : Axis) :
    turn p N (step x i) = step (turn p N x) (p i) := by
  funext j
  obtain ⟨k,rfl⟩ := p.surjective j
  rw [look,step,step,Pi.add_apply,Pi.add_apply,look]
  by_cases q : i = k
  · subst k
    rw [Pi.single_eq_same,Pi.single_eq_same]
    rfl
  rw [Pi.single_eq_of_ne (Ne.symm q),Pi.single_eq_of_ne (p.injective.ne (Ne.symm q))]
  rfl

def axisMap (U : Field N) : Field (N ∘ p) :=
  U ∘ (Equiv.prodCongr (turn p N) p)

lemma mapped (U : Field N) (x : Site (N ∘ p)) (i : Axis) :
    axisMap p U (x,i) = U (turn p N x,p i) := rfl

lemma axis_law : MeasurePreserving (axisMap (N := N) p) (prior N) (prior (N ∘ p)) := by
  unfold prior
  refine Bridge.preserve (by unfold axisMap; fun_prop) rfl (fun _ _ => rfl) ?_
  intro U
  refine ⟨U ∘ (Equiv.prodCongr (turn p N) p).symm,?_⟩
  funext a
  rcases a with ⟨x,i⟩
  simp [axisMap]

lemma hop_shift (U : Field N) (x y : Site (N ∘ p)) (c d : Color) (i : Axis) :
    shift (axisMap p U) i x y c d = shift U (p i) (turn p N x) (turn p N y) c d := by
  simp only [shift,seam,← advance,Equiv.apply_eq_iff_eq,mapped,look]
  rfl

end Rigid

end
end YMCS.Torus
