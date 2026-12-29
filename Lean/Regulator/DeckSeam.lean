import DeckSite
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

lemma turn_add (x : Site M) (z w : Offset) :
    turn x (z+w) = turn x z * turn (atOffset x z) w := by
  unfold turn
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have v : ((x i).val + z i) % (M i).val = ((atOffset x z i).val:ℤ) := by
    rw [← ZMod.val_intCast]
    simp [atOffset]
  rw [Pi.add_apply,← add_assoc,SpinSigns.count (by positivity),v]

lemma step_turn (x : Site M) (z : Offset) (i : Axis) :
    seam x i * turn (step x i) z = turn x z * seam (atOffset x z) i := by
  have h := turn_add x (0+e i) z
  rw [turn_next,turn_zero,one_mul,at_next,at_zero,add_comm _ z,zero_add,turn_next] at h
  exact h.symm

lemma turn_square (x : Site M) (z : Offset) : turn x z * turn x z = 1 := by
  unfold turn
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  unfold SpinSigns.sign SpinSigns.χ
  split <;> simp

lemma turn_star (x : Site M) (z : Offset) : star (turn x z) = turn x z := by
  unfold turn
  rw [star_prod]
  refine prod_congr rfl fun i _ => ?_
  unfold SpinSigns.sign SpinSigns.χ
  split <;> simp

def liftOffset (x : Site M) : Offset := fun i => (x i).val

lemma at_lift (x y : Site M) : atOffset y (liftOffset x) = y+x := by
  funext i; simp [atOffset,liftOffset]

variable (a : Double M N)
def Double.phase (y : Site N) := Repeated.turn y (liftOffset (a.turn 0))

lemma Double.turn_addition (y : Site N) : a.turn y = y + a.turn 0 := by
  have e := a.turn_move 0 (liftOffset y)
  rw [at_lift,at_lift,zero_add,add_comm] at e
  exact e

lemma Double.phase_seam (y : Site N) (i : Axis) :
    seam y i * a.phase (Torus.step y i) = a.phase y * seam (a.turn y) i := by
  have e := step_turn y (liftOffset (a.turn 0)) i
  rw [at_lift,← a.turn_addition] at e
  exact e

end Repeated

end
end YMCS.Torus.Vacuum.Forest
