import CurlTones
/-!
# Four plaquettes with the same lower-corner and orientation convention as the regulator
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open ProbabilityTheory
open scoped RealInnerProductSpace
variable {v w : Rows} {c d : Color} {t u : ℕ}

open Torus
variable {L : ℕ+}

variable {a b : Axis} {x : Point L}

abbrev Links (L : ℕ+) (V : Type) := Point L → Axis → V

def face {V : Type} [AddCommGroup V] (A : Links L V) (x : Point L) (a b : Axis) : V :=
    A x a + A (x + stepVec L a) b - A (x + stepVec L b) a - A x b
def leaves {V : Type} [AddCommGroup V] (A : Links L V) (x : Point L) (a b : Axis) : V :=
    ∑ s : Bool, ∑ t : Bool, face A (back (back x b t) a s) a b

lemma face_def (A : Links L ℂ) (x : Point L) (a b : Axis) :
    face A x a b = TreeQuotient.curl (stepVec L) A x a b := rfl

lemma leaves_gauge (A : Links L ℂ) (f : Point L → ℂ) (x : Point L) (a b : Axis) :
    leaves (A + TreeQuotient.grad (stepVec L) f) x a b = leaves A x a b := by
  simp only [leaves,face_def,TreeQuotient.gauge]

lemma tone_face (r : Axis → ℕ) (w : Row) (x : Point L) (a b : Axis) :
    face ((Cells.wave (tone L r)).field w) x a b =
      tone L r x * (slope L (r a) * w b - slope L (r b) * w a) := by
  change tone L r x * w a + tone L r (x + stepVec L a) * w b -
    tone L r (x + stepVec L b) * w a - tone L r x * w b = _
  rw [AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,tone_step,tone_step,slope,slope]
  ring

lemma tone_shifted (r : Axis → ℕ) (x : Point L) (a : Axis) :
    tone L r (back x a true) = tone L r x * conj (phase L (r a)) := by
  change tone L r (x - stepVec L a) = _
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,tone_back]

lemma tone_leaves (r : Axis → ℕ) (w : Row) (x : Point L) (a b : Axis) :
    leaves ((Cells.wave (tone L r)).field w) x a b =
      4 * tone L r x * (avg L (r a) * avg L (r b)) *
        (slope L (r a) * w b - slope L (r b) * w a) := by
  have e (y : Point L) (d : Axis) : back y d false = y := rfl
  simp only [leaves,Fintype.sum_bool,tone_face,e,tone_shifted,avg]
  ring

#print axioms face_def
#print axioms leaves_gauge
#print axioms tone_face
#print axioms tone_leaves

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
