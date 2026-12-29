import CurlZero
/-!
# The nearest-neighbor Laplacian and its exact eigenvalues on characters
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

variable {y : Point L} {r : Grid L}

def laplace (f : Point L → ℂ) (x : Point L) :=
    ∑ a : Axis, (2*f x - f (x + stepVec L a) - f (x - stepVec L a))

lemma laplace_sum {ι : Type} [Fintype ι] (f : ι → Point L → ℂ) (x : Point L) :
    laplace (fun y => ∑ i, f i y) x = ∑ i, laplace (f i) x := by
  simp only [laplace,mul_sum,← sum_sub_distrib]
  rw [sum_comm]

lemma laplace_div (f : Point L → ℂ) (w : ℂ) (x : Point L) :
    laplace (fun y => f y / w) x = laplace f x / w := by
  simp only [laplace,← mul_div_assoc,← sub_div,sum_div]

lemma laplace_edge (r : Grid L) (x : Point L) (a : Axis) :
    2*charOf r x - charOf r (x + stepVec L a) - charOf r (x - stepVec L a) =
      (omega L (pitchOf r a):ℂ) * charOf r x := by
  simp only [charOf,sub_eq_add_neg,AddChar.map_add_eq_mul,tone_step,tone_back]
  have e := phase_sum L (pitchOf r a)
  push_cast at e
  linear_combination -(tone L (pitchOf r) x) * e

lemma laplace_char (r : Grid L) (x : Point L) :
    laplace (charOf r) x = (stiffness r:ℂ) * charOf r x := by
  simp only [laplace,laplace_edge,← sum_mul]
  congr 1
  rw [Fin.sum_univ_three]
  simp [stiffness,pitchOf,pitch,denom]

def greenTerm (r : Grid L) (x : Point L) := charOf r x / (stiffness r:ℂ)
def propagator (x : Point L) := (∑ r : Grid L, greenTerm r x) / (L:ℂ)^3

lemma laplace_term (r : Grid L) (x : Point L) :
    laplace (greenTerm r) x = charOf r x - if r = 0 then 1 else 0 := by
  unfold greenTerm
  rw [laplace_div,laplace_char]
  by_cases g : r = 0
  · subst r
    simp [static_tone,(stiff_zero (0 : Grid L)).mpr rfl]
  rw [if_neg g,sub_zero,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (stiff_pos r g).ne')]

#print axioms laplace_char
#print axioms laplace_term

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
