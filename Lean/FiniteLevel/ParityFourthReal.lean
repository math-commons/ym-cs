import ParityFourthNormalize
import JetOddResponse
/-!
# The odd part with real reference marks, before specializing the background
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
open Torus.WilsonLoop.Marked
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (tag : α → Option (Fin 2)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin 2 ↪ ι) (hit : Support V j tag)


def realUpToThree := ∀ (i : Fin 2) (d : ℕ), 1 ≤ d → d ≤ 3 →
  ∀ X, (Y V P tag v s i d X).im = 0

def realHigh (i : Fin 2) (d : ℕ) (X : ι → Colour.Triple) :=
  (Y V P tag v s i d X).re

def oddOne (X : ι → Colour.Triple) := (U V P tag v s 1 X).im
def oddTwo (X : ι → Colour.Triple) := (termTwo V P tag v s X).im

def oddFour (X : ι → Colour.Triple) :=
  let a := realHigh V P tag v s 0
  let b := realHigh V P tag v s 1
  oddOne V P tag v s X * (a 1 X * b 2 X + a 2 X * b 1 X) +
    oddTwo V P tag v s X * (a 1 X * b 1 X)

variable (f : realUpToThree V P tag v s)
include f
omit [LinearOrder ι] [Fintype ι] [Countable α]

theorem joint_im (X : ι → Colour.Triple) :
    (jointFour V P tag v s X).im = oddFour V P tag v s X := by
  simp only [jointFour,Complex.mul_im,Complex.add_im,Complex.add_re,Complex.mul_re,
    f 0 1 le_rfl (by decide),f 1 1 le_rfl (by decide),f 0 2 (by decide) (by decide),f 1 2 (by decide) (by decide),f 0 3 (by decide) le_rfl,f 1 3 (by decide) le_rfl,
    zero_mul,mul_zero,sub_zero,zero_add,add_zero,oddFour,realHigh,oddOne,oddTwo]

theorem two_real (X : ι → Colour.Triple) :
    (jointTwo V P tag v s X).im = 0 ∧
    (jointTwo V P tag v s X).re = realHigh V P tag v s 0 1 X * realHigh V P tag v s 1 1 X := by
  simp [jointTwo,Complex.mul_im,Complex.mul_re,f 0 1 le_rfl (by decide),f 1 1 le_rfl (by decide),realHigh]

theorem odd_mean_two (i : Fin 2) (X : ι → Colour.Triple) :
    (meanTwo V P tag v s i X).im = oddOne V P tag v s X * realHigh V P tag v s i 1 X := by
  simp [meanTwo,Complex.mul_im,f i 1 le_rfl (by decide),f i 2 (by decide) (by decide),
    oddOne,realHigh]

#print axioms joint_im
#print axioms two_real
#print axioms odd_mean_two
end YMCS.Curvature.Jet.Response
end
