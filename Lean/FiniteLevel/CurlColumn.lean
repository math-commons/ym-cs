import CurlMaxwell
/-!
# The Maxwell image of a Green column is a coordinate modulo harmonic and exact links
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

def column (x : Point L) (a : Axis) : Links L ℝ :=
    fun y b => if a = b then scalar (x-y) else 0

def pole (y : Point L) (b : Axis) : Links L ℝ :=
    fun x a => if x = y ∧ a = b then 1 else 0

def background (L : ℕ+) (b : Axis) : Links L ℝ :=
    fun _ a => if a = b then 1/(L:ℝ)^3 else 0

def potential (y : Point L) (b : Axis) (x : Point L) :=
    scalar (x-y) - scalar (x-(y+stepVec L b))

lemma divergence_column (x y : Point L) (a : Axis) :
    divergence (column x a) y =
      scalar (x-y) - scalar ((x+stepVec L a)-y) := by
  rw [divergence,sum_eq_single_of_mem a (mem_univ _)]
  · simp [column,show x-(y-stepVec L a) = x+stepVec L a-y by abel]
  intro b _ g
  simp [column,Ne.symm g]

lemma stencil_column (x y : Point L) (a b : Axis) :
    stencil (fun z => column x a z b) y = pole y b x a - background L b x a := by
  by_cases g : a = b
  · have e : stencil (fun z => column x a z b) y = stencil scalar (x-y) := by
      unfold stencil
      refine sum_congr rfl fun d _ => ?_
      simp only [column,if_pos g,show x-(y+stepVec L d) = x-y-stepVec L d by abel,
        show x-(y-stepVec L d) = x-y+stepVec L d by abel]
      ring
    rw [e,stencil_scalar]
    simp [pole,background,g,sub_eq_zero]
  simp [stencil,column,pole,background,g]

theorem column_image (x y : Point L) (a b : Axis) :
    maxwell (column x a) y b = pole y b x a - background L b x a +
      gradientAt (potential y b) x a := by
  rw [maxwell_formula,stencil_column,gradientAt,divergence_column,divergence_column]
  unfold gradientAt potential
  ring

#print axioms divergence_column
#print axioms stencil_column
#print axioms column_image

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
