import LevelSourceCenter
import LevelSourceParts
/-!
# Exact local expansion about the jointly chosen center
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
variable (T : Input ι α r) {q p : Vec ι}
variable [Fintype α] {ε : ℝ}
def sumAt (Y : Vec ι) := ∑ a, T.f a Y

lemma field_add (X Y Z : Vec ι) : field (X+Y) Z = field X Z + field Y Z := by
  simp [field,Cut.dot,add_mul,sum_add_distrib]

lemma field_sub (X Y Z : Vec ι) : field X (Y-Z) = field X Y - field X Z := by
  simp [field,Cut.dot,mul_sub,sum_sub_distrib]

lemma identity (hq : ‖q‖ ≤ r) (Y : Vec ι) :
    sumAt T Y = sumAt T q + field (grad T q) (Y-q) + mass (expand T hq) (Y-q) := by
  rw [grad,duality,collect,_root_.sum_apply,mass,sumAt,sumAt,← sum_add_distrib,
    ← sum_add_distrib]
  exact sum_congr rfl fun a _ => reassemble T q a Y

def newConst (c : ℂ) (q : Vec ι) := c + sumAt T q - field (grad T q) q

theorem shifted (hq : ‖q‖ ≤ r) (e : p + grad T q = q) (c : ℂ) (Y : Vec ι) :
    c + field p Y + sumAt T Y =
      newConst T c q + field (source (realDir q) (imagDir q)) Y +
        mass (expand T hq) (Y-source (realDir q) (imagDir q)) := by
  have a : field q Y = field p Y + field (grad T q) Y := by rw [← field_add,e]
  rw [split,a,newConst,identity T hq Y,field_sub]
  ring

#print axioms shifted

end Source

end YMCS.Level.PureGuard
