import LoopStepGuard
/-!
# Propagation in one side without a divisibility condition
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

variable {β : ℝ} {l m n r s : ℕ} {i j : Axis}
variable (g : Guard N β l) (p : i ≠ j)
include g p

theorem scale_row (a : 0 < r) (b : r ≤ m)
    (u : 2*m ≤ (N i).val) (v : 2*s ≤ (N j).val) :
    m * Real.log (R N β l i j (2*r) (2*s)) ≤ r * Real.log (R N β l i j (2*m) (2*s)) := by
  obtain ⟨w,e⟩ := g.even i
  let c : Cut N := ⟨i,0,w,e⟩
  have hc : (N i).val = c.width + c.width := c.period_width
  let f (z : ℕ) := R N β l i j (2*z) (2*s)
  have hf (z : ℕ) (t : z ≤ m) : 0 < f z := g.positive p (by omega) v
  have hz : f 0 = 1 := by
    simp only [f,Nat.mul_zero,R]
    exact Tile.zero g.even g.weak l _ _ _
  refine secant (f:=fun z => Real.log (f z)) (by rw [hz,Real.log_one]) ?_ a b
  intro z t
  refine log_convex (hf z (by omega)) (hf (z+1) (by omega)) (hf (z+2) t) ?_
  intro x
  have d := Reference.test c g.even g.weak (show j ≠ c.axis from p.symm) l (2*s) x
    (u:=z) (v:=z+2) (by omega) (by omega)
  unfold f
  rw [show 2*(z+1)=z+(z+2) by omega]
  exact d

end Step

#print axioms Step.scale_row

end YMCS.Torus.WilsonLoop.Time
