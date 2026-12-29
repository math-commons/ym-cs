import RefPair
import RefInsertion
/-!
# Bounding the signed reflected signal by the price of adding mixed cumulants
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

namespace Reference
open Vacuum.Forest
variable {i j : Axis} {m n l s : ℕ} {β : ℝ}


theorem reflected_cost (c : Cut N) (p : i ≠ c.axis) (q : j ≠ c.axis) (s : Site N)
    (u : c.height s ≤ c.width) (d : EvenBox N) (b : 1 ≤ β) (m n l : ℕ)
    (r : 0 < R N β l i j m n)
    {I : Type} [Fintype I] {K : I → I → ℂ} {a w : I → ℝ} {Z : (I → ℂ) → ℂ}
    (h : YMCS.Wilson.Activity.Rule Z K) (t : YMCS.Wilson.Activity.Budget K w a)
    {x y : I → ℂ} (hx : ∀ k, ‖x k‖ ≤ w k)
    {f : ℂ}
    (base : (expectation β l (rectangle s i j m n).value)^2 = f * Z x)
    (live : joint c s i j m n β l = f * Z y) :
    let signal := joint c s i j m n β l / (expectation β l (rectangle s i j m n).value)^2 - 1
    0 ≤ signal ∧ ‖signal‖ ≤ Real.exp (YMCS.Wilson.Activity.cost a x y univ) - 1 := by
  refine ⟨sub_nonneg.mpr (paired_ratio c p q s u d b m n l r),?_⟩
  have nz : (expectation β l (rectangle s i j m n).value)^2 ≠ 0 := by
    rw [rectangle_real d β b]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr r.ne')
  exact YMCS.Wilson.Activity.shared h t x y hx base live nz

#print axioms reflected_cost

end Reference
end YMCS.Torus.WilsonLoop.Time
