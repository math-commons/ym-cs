import RectModes
import RectTree
import DeckSeam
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
/-- A translation by an element of the kernel. It acts on every site
on the upper torus and refines by the cell size. -/
structure Translation (a : Rect M N) where
  step : Site N
  fixed : a.project step = 0

open YMCS.HighForm
variable {a : Rect M N} (g : Translation a)

lemma cell_add (l : ℕ+) (y z : Site M) :
    Cells.start l (y+z) = Cells.start l y + Cells.start l z := by
  funext i
  simp only [Cells.start,Pi.add_apply,ZMod.val_add]
  rw [← Nat.cast_add,← Nat.mul_add]
  exact Cells.scale _ _ _

lemma cell_zero (l : ℕ+) : Cells.start l (0 : Site M) = 0 := by
  funext i
  simp [Cells.start]

def Translation.finer (l : ℕ+) : Translation (a.finer l) :=
  ⟨Cells.start l g.step,by rw [a.corner,g.fixed,cell_zero]⟩

def Translation.turn : Site N ≃ Site N := Equiv.addRight g.step

lemma Translation.turn_same (y : Site N) : a.project (g.turn y) = a.project y := by
  change a.project (y + g.step) = _
  rw [map_add,g.fixed,add_zero]

lemma Translation.turn_move (y : Site N) (z : Offset) :
    g.turn (atOffset y z) = atOffset (g.turn y) z := by
  funext i
  change y i + ↑(z i) + g.step i = y i + g.step i + ↑(z i)
  rw [add_right_comm]

lemma Translation.turn_corner (y : Site N) :
    (g.finer l).turn (Cells.start l y) = Cells.start l (g.turn y) :=
  (cell_add l y g.step).symm

def Translation.roll (V : Field N) : Field N := fun e => V (g.turn e.1,e.2)

lemma Translation.roll_copy (U : Field M) : g.roll (a.copy U) = a.copy U := by
  funext e
  simp only [Rect.copy,Translation.roll,g.turn_same]

lemma Translation.roll_local (V : Field N) (y : Site N) :
    Same (g.turn y) y V (g.roll V) := by
  intro z i
  simp only [Translation.roll,g.turn_move]

lemma Translation.roll_step (y : Site N) (i : Axis) :
    g.turn (Torus.step y i) = Torus.step (g.turn y) i := by
  simpa only [at_next,at_zero] using g.turn_move y (0 + e i)

def Translation.phase (y : Site N) := Repeated.turn y (liftOffset (g.turn 0))

lemma Translation.turn_addition (y : Site N) : g.turn y = y + g.turn 0 := by
  have e := g.turn_move 0 (liftOffset y)
  rw [at_lift,at_lift,zero_add,add_comm] at e
  exact e

lemma Translation.phase_seam (y : Site N) (i : Axis) :
    seam y i * g.phase (Torus.step y i) = g.phase y * seam (g.turn y) i := by
  have e := step_turn y (liftOffset (g.turn 0)) i
  rw [at_lift,← g.turn_addition] at e
  exact e

end Repeated

end
end YMCS.Torus.Vacuum.Forest
