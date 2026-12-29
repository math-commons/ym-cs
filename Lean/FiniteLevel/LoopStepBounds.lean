import LoopStepMoving
import ScreenBound
/-!
# The pair and one-loop price inputs follow from signed layer contraction
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

variable {β : ℝ} {i j : Axis}
variable (c : Cut N) (p : i ≠ c.axis) (q : j ≠ c.axis)
include p q

def insertion (c : Cut N) (p : i ≠ c.axis) (q : j ≠ c.axis)
    (x : Site N) (m n : ℕ) : Layer N c.axis where
  atSite := x
  fn := (rectangle x i j m n).value
  cont := (rectangle x i j m n).continuous
  bound := (rectangle x i j m n).bound
  depends := Tile.rectangle_on p q x _ _

lemma pair_le (d : EvenBox N) (l : ℕ) (x : Site N) (m n : ℕ) :
    ‖Reference.joint c x i j m n β l‖ ≤ 1 := by
  have k := Layer.expectation_bound d β l
    [insertion c p q (c.image x) m n,insertion c p q x m n]
  change ‖expectation β l (fun U => (rectangle (c.image x) i j m n).value U *
    ((rectangle x i j m n).value U * 1))‖ ≤ 1 at k
  simpa only [Reference.joint,mul_one] using k

lemma one_le (d : EvenBox N) (b : 1 ≤ β) (l m n : ℕ) : R N β l i j m n ≤ 1 := by
  have k := Layer.expectation_bound d β l [insertion c p q 0 m n]
  change ‖expectation β l (fun U => (rectangle 0 i j m n).value U * 1)‖ ≤ 1 at k
  simp only [mul_one,rectangle_real d β b,
    Complex.norm_real,Real.norm_eq_abs] at k
  exact (le_abs_self _).trans k

end Step

#print axioms Step.pair_le
#print axioms Step.one_le

end YMCS.Torus.WilsonLoop.Time
