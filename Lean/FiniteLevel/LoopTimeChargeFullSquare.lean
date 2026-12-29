import LoopTimeChargeSolo
/-!
# Exact expectation identity for the square of the unnormalized character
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)

variable (x : Base N)

def sizeSq (m : ℕ) (U : Field N) := full m (winding e x U) ^ 2

lemma sizeSq_cont (m : ℕ) : Continuous (sizeSq e x m) :=
  (continuous_const.mul (obs_cont e x m)).pow 2

lemma read_sizeSq (β : ℝ) (k m : ℕ) :
    expectation β k (sizeSq e x m) =
      ((m:ℂ)+1)^2 * correlation e β k m x x := by
  rw [correlation,← expect_scale]
  apply congrArg
  funext U
  simp only [sizeSq,full,observable,char_real,sq]
  ring

lemma sizeSq_step (β : ℝ) (k m : ℕ) :
    expectation β k (sizeSq e x (m+1)) - expectation β k (sizeSq e x m) =
      ((↑(2*(m+1):ℕ):ℂ)+1) * expectation β k (observable e x (2*(m+1))) := by
  rw [← expect_sub _ _ (sizeSq_cont e x _) (sizeSq_cont e x _),← expect_scale]
  apply congrArg
  funext U
  exact char_step m (winding e x U)

end Charge

#print axioms Charge.sizeSq_cont
#print axioms Charge.read_sizeSq
#print axioms Charge.sizeSq_step

end YMCS.Torus.WilsonLoop.Time
