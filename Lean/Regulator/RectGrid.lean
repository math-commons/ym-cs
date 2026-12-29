import RectCommon
import RepeatGrid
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
def Rect.copy (b : Rect M N) (U : Field M) : Field N :=
  fun i => U (b.project i.1,i.2)

lemma Rect.modulus (a : Rect M N) (y : Site N) (i : Axis) :
    a.project y i = ZMod.castHom (a i) _ (y i) := rfl

lemma Rect.equiv (a : Rect M N) :
    ∃ p : Site N ≃ Site M × a.Sheets, ∀ y, (p y).1 = a.project y :=
  ⟨a.split,fun _ => rfl⟩

lemma Rect.more (a : Rect M N) (h : Tall m M) : Tall m N :=
  fun i => (h i).trans (a.grows i)

lemma Rect.same (a : Rect M N) (U : Field M) (y : Site N) :
    Same (a.project y) y U (a.copy U) := by
  intro z i
  rw [Rect.copy]
  simp only [a.moves]

lemma Rect.corner (a : Rect M N) (l : ℕ+) (y : Site N) :
    (a.finer l).project (Cells.start l y) = Cells.start l (a.project y) := by
  funext i
  rw [Rect.modulus,Cells.start,map_natCast,Cells.start,Rect.modulus,ZMod.castHom_apply,
    ZMod.cast_eq_val,ZMod.val_natCast]
  exact (Cells.scale l.val (y i).val (M i).val).symm

lemma Rect.tree (a : Rect M N) (l : ℕ+) (x : Site (fine l N)) :
    Cells.tree l M ((a.finer l).project x) = Cells.tree l N x := by
  unfold Cells.tree
  congr 1
  funext i
  rw [Rect.modulus,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
  exact Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)

lemma Rect.prediction (a : Rect M N) (U : Field (fine l M)) :
    Vacuum.predict l N ((a.finer l).copy U) = a.copy (Vacuum.predict l M U) := by
  funext z
  rcases z with ⟨y,i⟩
  have u := ((a.finer l).same U (Cells.start l y)).agrees (13*l.val)
  rw [a.corner] at u
  exact (u.predicts i).symm

end Repeated

end
end YMCS.Torus.Vacuum.Forest
