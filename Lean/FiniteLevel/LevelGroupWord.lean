import LevelDualEnd
import ComplexAbsolute
/-!
# Coordinate monomials and their norm bounds on a complex unit polydisk
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Group
open Source Station YMCS.Torus YMCS.Torus.Vacuum
open scoped ENNReal
variable {ι α : Type} [Fintype ι] {r C ε : ℝ}
structure Words (ι α : Type) where
  S : α → Finset ι
  some : ∀ a, (S a).Nonempty
  d : α → ℕ
  loc : ∀ a, Fin (d a) → ι
  color : ∀ a, Fin (d a) → Axis
  mem : ∀ a j, loc a j ∈ S a

variable (T : Words ι α) (c : α → ℂ)

def prodAt (a : α) (Y : Vec ι) := ∏ j, Y (T.loc a j) (T.color a j)
def term (Y : Vec ι) (a : α) := c a * prodAt T a Y
def read (Y : Vec ι) := ∑' a, term T c Y a

lemma coord (a : α) (j : Fin (T.d a)) (Y : Vec ι) :
    ‖Y (T.loc a j) (T.color a j)‖ ≤ ‖Y‖ :=
  (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)

lemma bound {Y : Vec ι} (h : ‖Y‖ ≤ 1) (a : α) :
    ‖term T c Y a‖ ≤ ‖c a‖ := by
  rw [term,norm_mul,prodAt,norm_prod]
  exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
    fun j _ => (coord T a j Y).trans h)

theorem summable {Y : Vec ι} (h : ‖Y‖ ≤ 1) (q : Summable (fun a => ‖c a‖)) :
    Summable (term T c Y) := q.of_norm_bounded (bound T c h)

#print axioms summable

end Group

end YMCS.Level.PureGuard
