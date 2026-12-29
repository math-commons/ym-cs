import CurlLinkLaw
/-!
# The Hessian of the plaquette energy as Laplacian plus a gradient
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

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

def maxwell (A : Links L V) (y : Point L) (b : Axis) :=
    ∑ a : Axis, (face A y b a - face A (y - stepVec L a) b a)

def divergence (A : Links L V) (y : Point L) :=
    ∑ a : Axis, (A y a - A (y - stepVec L a) a)

def stencil (f : Point L → V) (y : Point L) :=
    ∑ a : Axis, (f y + f y - f (y + stepVec L a) - f (y - stepVec L a))

def gradientAt (f : Point L → V) (y : Point L) (b : Axis) := f (y + stepVec L b) - f y

lemma maxwell_formula (A : Links L V) (y : Point L) (b : Axis) :
    maxwell A y b = stencil (fun z => A z b) y + gradientAt (divergence A) y b := by
  unfold maxwell stencil gradientAt divergence
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [face,face,sub_add_cancel,show y - stepVec L a + stepVec L b =
      y + stepVec L b - stepVec L a by abel]
  abel

lemma maxwell_map (f : V →+ W) (A : Links L V) (y : Point L) (b : Axis) :
    f (maxwell A y b) = maxwell (fun z a => f (A z a)) y b := by
  simp only [maxwell,face,map_sum,map_sub,map_add]

lemma gradient_face (f : Point L → V) (y : Point L) (a b : Axis) :
    face (gradientAt f) y a b = 0 := by
  unfold face gradientAt
  rw [add_right_comm y (stepVec L a)]
  abel

lemma stencil_scalar (x : Point L) :
    stencil scalar x = (if x = 0 then 1 else 0) - 1/(L:ℝ)^3 := by
  apply Complex.ofReal_injective
  have h := laplace_green x
  rw [stencil]
  push_cast
  simp only [scalar_real,← two_mul]
  simpa only [laplace,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero] using h

#print axioms maxwell_formula
#print axioms maxwell_map
#print axioms gradient_face
#print axioms stencil_scalar

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
