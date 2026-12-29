import RectMotion
import DeckAction
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
open YMCS.HighForm

variable {a : Rect M N} (g : Translation a)

theorem Translation.roll_prediction (Z : Field (fine l N)) :
    Vacuum.predict l N ((g.finer l).roll Z) = g.roll (Vacuum.predict l N Z) := by
  funext w
  rcases w with ⟨y,i⟩
  have u := ((g.finer l).roll_local Z (Cells.start l y)).agrees (13*l.val)
  rw [g.turn_corner] at u
  exact (u.predicts i).symm

theorem Translation.roll_distance (Z : Field (fine l N)) (V : Field N) :
    Vacuum.distance l N ((g.finer l).roll Z) (g.roll V) = Vacuum.distance l N Z V := by
  unfold Vacuum.distance lag
  rw [g.roll_prediction]
  exact sum_congr rfl fun i _ => g.turn.sum_comp
    (fun y => defect (V (y,i) * (Vacuum.predict l N Z (y,i))⁻¹))

theorem Translation.roll_kernel (Z : Field (fine l N)) (V : Field N) (s : ℝ) :
    Slice.kernel l N s ((g.finer l).roll Z) (g.roll V) = Slice.kernel l N s Z V := by
  rw [normalized_kernel,normalized_kernel,g.roll_distance]

theorem Translation.roll_energy (V : Field N) : Torus.energy (g.roll V) = Torus.energy V := by
  rw [Torus.energy,Torus.energy,← Equiv.sum_comp g.turn (fun x =>
    ∑ i : Axis, (1 - (face V x (i+1) (i+2)).val.trace.re / 2))]
  simp only [face,Translation.roll,g.roll_step]

lemma Translation.roll_marked (y : Site (fine l N)) (i : Axis) :
    Slice.marked l N ((g.finer l).turn y,i) ↔ Slice.marked l N (y,i) := by
  rw [← a.marked,Translation.turn_same,a.marked]

def Translation.rev : Translation a := ⟨-g.step,by rw [map_neg,g.fixed,neg_zero]⟩

lemma Translation.undo (y : Site N) : g.rev.turn (g.turn y) = y := add_neg_cancel_right _ _

lemma Translation.undo_fine (y : Site (fine l N)) :
    (g.rev.finer l).turn ((g.finer l).turn y) = y := by
  change y + Cells.start l g.step + Cells.start l (-g.step) = _
  rw [add_assoc,← cell_add,add_neg_cancel,cell_zero,add_zero]

def Translation.shiftSite (i : Slice.Free l N) : Slice.Free l N :=
  ⟨((g.finer l).turn i.val.1,i.val.2),mt (g.roll_marked _ _).mp i.property⟩

def Translation.alias (l : ℕ+) : Slice.Free l N ≃ Slice.Free l N where
  toFun := g.shiftSite
  invFun := g.rev.shiftSite
  left_inv x := Subtype.ext (Prod.ext (g.undo_fine _) rfl)
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · change x.val.1 + Cells.start l (-g.step) + Cells.start l g.step = _
      rw [add_assoc,← cell_add,neg_add_cancel,cell_zero,add_zero]
    · rfl

lemma Translation.slot_same (i : Slice.Free l N) :
    a.slot (g.alias l i) = a.slot i :=
  Subtype.ext (Prod.ext ((g.finer l).turn_same _) rfl)

lemma Translation.roll_displace (Z : Field (fine l N)) (v : Modes l N) :
    Slice.displace l N ((g.finer l).roll Z) (v ∘ g.alias l) =
      (g.finer l).roll (Slice.displace l N Z v) := by
  funext i
  rcases i with ⟨x,j⟩
  by_cases e : Slice.marked l N (x,j)
  · simp only [Slice.displace,Translation.roll,dif_pos e,dif_pos ((g.roll_marked _ _).mpr e)]
  · have q := mt (g.roll_marked x j).mp e
    have t : g.alias l ⟨(x,j),e⟩ = ⟨((g.finer l).turn x,j),q⟩ :=
      rfl
    simp only [Slice.displace,Translation.roll,dif_neg e,dif_neg q,Function.comp_apply,t]

end Repeated

end
end YMCS.Torus.Vacuum.Forest
