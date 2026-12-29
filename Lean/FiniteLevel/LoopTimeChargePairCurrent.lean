import LoopTimeChargeAngular
/-!
# A directly measurable necessary screening response for each pair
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

def pairProbe {x y : Base N} (a : x ≠ y) (h : y.2 = x.2) (m : ℕ) : Probe x m where
  fn := chargedPair x y m
  type := pair_pos _ _ _
  bound := pair_bound _ _ _
  depends g r u := by simp only [chargedPair,entry,u x rfl,u y h]
  pinning := pair_shift a m

def angular (β : ℝ) (k m : ℕ) (x y : Base N) (t : ℝ) :=
  ∫ b, (Torus.gauge β b.1:ℂ) * (chargedPair x y m (loop e b) *
    (dirac (altered e x t b)).det ^ k) ∂lawSample N

def pairCurrent (β : ℝ) (k m : ℕ) (x y : Base N) :=
  (deriv (angular e β k m x y) 0).im / (((n:ℝ)+1)*‖Z N β k‖)

theorem pair_screening (d : EvenBox N) (p : 1 ≤ β) (k m : ℕ)
    {x y : Base N} (a : x ≠ y) (h : y.2 = x.2) :
    |m * (correlation e β k m x y).re + pairCurrent e β k m x y| ≤
      Real.exp 4 / Real.sqrt (((n:ℝ)+1)/β) := by
  have b := screening e (pairProbe a h m) d p k
  rw [current_deriv] at b
  rw [← distinct _ _ _ _ a]
  exact b

end Charge

#print axioms Charge.pairProbe
#print axioms Charge.pair_screening

end YMCS.Torus.WilsonLoop.Time
