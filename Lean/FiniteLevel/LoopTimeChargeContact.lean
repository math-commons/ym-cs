import LoopTimeChargeClasses
/-!
# Contact lower bound and exponential suppression at every separated site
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

theorem equal_time (d : EvenBox N) (p : 1 ≤ β) (k m : ℕ) (x : Base N) :
    (1/4^m:ℝ) ≤ (correlation e β k m x x).re := by
  rw [← same]
  have a : Continuous (constantPiece (monomial m) (2^m)) := by
    unfold constantPiece
    have u := monomial_cont m
    fun_prop
  have b := measured_cont e β k (f:=localPair x m) (localPair_cont x m)
  have le := integral_mono_ae (μ:=haar)
    (a.integrable_of_hasCompactSupport (.of_compactSpace _))
    (b.integrable_of_hasCompactSupport (.of_compactSpace _))
    (Eventually.of_forall (local_lower e d p k m x))
  exact (monomial_lower m).trans (Complex.le_def.mp le).1

theorem separated_time (d : EvenBox N) (p : 1 ≤ β) (k m : ℕ)
    {x y : Base N} (a : x ≠ y) (h : y.2 = x.2)
    (l : 2*k ≤ m) (s : (m:ℝ)-2*k ≤ 8*β) :
    0 ≤ correlation e β k m x y ∧
    ‖correlation e β k m x y‖ ≤
      Real.exp (-((m:ℝ)-2*k)^2/16 * ((n+1)/β)) := by
  rw [← distinct _ _ _ _ a]
  exact exponential e d p k m a h l s

end Charge

#print axioms Charge.equal_time
#print axioms Charge.separated_time

end YMCS.Torus.WilsonLoop.Time
