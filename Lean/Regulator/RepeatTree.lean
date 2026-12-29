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

lemma Double.parent (a : Double M N) (l : ℕ+) (y : Site (fine l N)) :
    Cells.parent l M ((a.finer l).project y) = a.project (Cells.parent l N y) := by
  funext i
  rw [Double.project,Cells.parent,Double.project,Cells.parent,map_natCast,
    ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
  change (↑(((y i).val % (l.val * (M i).val))/l.val) : ZMod (M i).val) = _
  rw [Nat.mod_mul_right_div_self,ZMod.natCast_mod]

lemma Double.frame (a : Double M N) (U : Field (fine l M)) (y : Site (fine l N)) :
    Vacuum.frame l N ((a.finer l).copy U) y = Vacuum.frame l M U ((a.finer l).project y) := by
  let p := Cells.tree l N y
  have w := ((a.finer l).same U (Cells.start l (Cells.parent l N y))).agrees p.length
  have b := w.path p le_rfl
  rw [a.corner] at b
  unfold Vacuum.frame
  rw [a.tree,a.parent]
  exact b.symm

lemma Double.onTree (a : Double M N) (U : Field (fine l M)) (h : OnTree l M U) :
    OnTree l N ((a.finer l).copy U) := fun y => (a.frame U y).trans (h _)

lemma Double.step (a : Double M N) (y : Site N) (i : Axis) :
    a.project (Torus.step y i) = Torus.step (a.project y) i := by
  simpa only [at_next,at_zero] using a.moves y (0 + e i)

lemma Double.projection (a : Double M N) (U : Field (fine l M)) :
    Vacuum.project l N ((a.finer l).copy U) = (a.finer l).copy (Vacuum.project l M U) := by
  funext i
  simp only [Vacuum.project,rotate,Double.copy,a.frame,Double.step]

end Repeated

end
end YMCS.Torus.Vacuum.Forest
