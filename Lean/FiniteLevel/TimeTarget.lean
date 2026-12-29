import TimeSquare
/-!
# The signed target on the common coarse graph
One-sided comparisons on the two coarse time lengths allow a separate
volume slope for every spatial base and every refinement.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace Decimation
open MeasureTheory
variable {M : Shape}

def Price (B : Schedule) (l j x y : ℕ) (e : ℝ) :=
  ∃ a : ℝ, a - e ≤ bill B l j 1 x y ∧ bill B l j 2 x y ≤ 2*a + e

variable {B : Schedule} {l j r x y : ℕ} {e : ℝ}

theorem Price.loss (h : Price B l j x y e) (b : 0 < x) (c : 0 < y) :
    timeLoss (B.logs l j) x y ≤ 3*e := by
  obtain ⟨_,a,d⟩ := h
  rw [comparison B l j b c]
  linarith only [a,d]

def SixPrice (B : Schedule) (l j r : ℕ) :=
  exp (offset (B.logs l j)) ≤ r+1/8 ∧
  ∀ x y, OrderedBase x y → Price B l j x y (tolerance r / 18432)

def OnePrice (B : Schedule) (l j r : ℕ) :=
  SingleCut.count (B.logs l j) ≤ r+1/8 ∧
  Price B l j 4 4 (SingleCut.cellBudget r / 3)

theorem six (u : ∃ᶠ j in atTop, SixPrice B l j r) : B.JensenTest l r := by
  apply Schedule.six_test
  apply u.mono
  intro i a
  refine ⟨a.1,?_⟩
  intro x y w
  have v := (a.2 x y w).loss w.1 (w.1.trans w.2.1)
  linarith only [v]

theorem single (u : ∃ᶠ j in atTop, OnePrice B l j r) : B.SquareTest l r := by
  apply SingleCut.dyadic_square
  apply u.mono
  intro i a
  refine ⟨a.1,?_⟩
  linarith only [a.2.loss (by decide) (by decide)]

end Decimation

#print axioms Decimation.Price.loss
#print axioms Decimation.six
#print axioms Decimation.single

end FiveBox
end YMCS.Marked.FiniteLevel
