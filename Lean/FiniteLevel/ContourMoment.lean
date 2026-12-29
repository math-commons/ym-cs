import ContourBall
import ContourFiber
/-!
# A moment estimate from a tree ball and an upper comparison integral
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour

open MeasureTheory Real
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {p c : ℝ}

theorem tree_moment [IsFiniteMeasure ν]
    {g A w : Y → ℝ} (hg : Integrable g ν) (pos : ∀ y, 0 ≤ g y)
    {S : Set Y} (m : MeasurableSet S) (mass : exp p ≤ ν.real S)
    (low : ∀ y ∈ S, exp c ≤ g y) {V : ℝ}
    (hi : Integrable (fun y => g y * exp (A y)) ν)
    (hw : Integrable w ν) (test : ∀ y, g y * exp (A y) ≤ w y)
    (tree : (∫ y, w y ∂ν) ≤ exp (V + p + c)) :
    (∫ y, g y * exp (A y) ∂ν) ≤ exp V * (∫ y, g y ∂ν) := by
  refine (integral_mono hi hw test).trans (tree.trans ?_)
  rw [exp_add, exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ball_lower hg pos m mass (exp_pos _).le low) (exp_pos _).le

def lowerTree (v t d : ℝ) := -d*v - (3/2) * (2*v+1) * t
def upperTree (v t d : ℝ) := d*v - 3 * (v-1) * t

theorem powers (v t C : ℝ) :
    upperTree v t C - lowerTree v t C = 2*C*v + 9/2*t := by
  unfold upperTree lowerTree
  ring

theorem tree_budget {v t C : ℝ} (e : p+c = lowerTree v t C)
    (bound : t ≤ v) :
    upperTree v t C ≤ (2*C + 9/2) * v + p + c := by
  linarith only [powers v t C,e,bound]

#print axioms tree_moment
#print axioms powers
#print axioms tree_budget

end YMCS.Contour
