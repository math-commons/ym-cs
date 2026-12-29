import LoopTimeChargeRowTest
/-!
# Angular screening of arbitrary spin rows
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


variable (e : (N 2).val = n+1) (x : Base N)
def rowAngular (β : ℝ) (k m : ℕ) (w : SpinRow N) (t : ℝ) :=
  ∫ b, (Torus.gauge β b.1:ℂ) * (entry x (loop e b)^m * characterRow w (loop e b) *
    (dirac (altered e x t b)).det ^ k) ∂lawSample N

def spinCurrent (β : ℝ) (k m : ℕ) (w : SpinRow N) :=
  (deriv (rowAngular e x β k m w) 0).im / (((n:ℝ)+1)*‖Z N β k‖)

theorem spinValue_screen (d : EvenBox N) (p : 1 ≤ β) (k m : ℕ) (w : SpinRow N)
    (a : ∀ z ∈ w, z.1 ≠ x) (b : ∀ z ∈ w, z.1.2 = x.2) :
    |m * (expectation β k (fun U => observable e x m U * spinValue e w U)).re +
      spinCurrent e x β k m w| ≤ Real.exp 4 / Real.sqrt (((n:ℝ)+1)/β) := by
  have h : measured e β k (spinTestRow x w m a b).fn =
      expectation β k (fun U => observable e x m U * spinValue e w U) := by
    rw [measured_eq e β k (spinTestRow x w m a b).type.cont]
    apply congrArg
    funext U
    simp only [spinTestRow,spinValue_loop,entry,loop_conjugated,integral_mul_const]
    exact congrArg (· * spinValue e w U) (site_integral x ((monomial_cont m).comp (orbit_cont _)))
  have r := screening e (spinTestRow x w m a b) d p k
  rw [current_deriv,h] at r
  exact r

end Charge

#print axioms Charge.spinValue_screen

end YMCS.Torus.WilsonLoop.Time
