import RepeatHistory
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

lemma Double.same (a : Double M N) (U : Field M) (y : Site N) :
    Same (a.project y) y U (a.copy U) := by
  intro z i
  rw [Double.copy]
  simp only [a.moves]

lemma Same.agrees (h : Same x y U V) (n : ℕ) : Coupling.Match x y n U V := by
  intro p hp i
  obtain ⟨v,u⟩ := Coupling.lift_word p hp
  rw [u,u]
  have a {G : Shape} (x : Site G) : Coupling.place x v =
      atOffset x (fun j => (v j).val - (n:ℤ)) := by
    funext i
    simp [atOffset,Coupling.place,add_sub_assoc]
  rw [a,a]
  exact h _ i

lemma Double.corner (a : Double M N) (l : ℕ+) (y : Site N) :
    (a.finer l).project (Cells.start l y) = Cells.start l (a.project y) := by
  funext i
  rw [Double.project,Cells.start,map_natCast,Cells.start,Double.project,ZMod.castHom_apply,
    ZMod.cast_eq_val,ZMod.val_natCast]
  exact (Cells.scale l.val (y i).val (M i).val).symm

lemma Double.tree (a : Double M N) (l : ℕ+) (x : Site (fine l N)) :
    Cells.tree l M ((a.finer l).project x) = Cells.tree l N x := by
  unfold Cells.tree
  congr 1
  funext i
  rw [Double.project,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
  exact Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)

lemma Double.prediction (a : Double M N) (U : Field (fine l M)) :
    Vacuum.predict l N ((a.finer l).copy U) = a.copy (Vacuum.predict l M U) := by
  funext z
  rcases z with ⟨y,i⟩
  have u := ((a.finer l).same U (Cells.start l y)).agrees (13*l.val)
  rw [a.corner] at u
  exact (u.predicts i).symm

end Repeated

end
end YMCS.Torus.Vacuum.Forest
