import LoopTimeAuxCCPolynomial
/-!
# The compact spectral measure is determined by every integer sample including zero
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

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Beam
open scoped Polynomial BoundedContinuousFunction

variable {μ ν : FiniteMeasure Band}

theorem heat_unique (h : ∀ n : ℕ, heat μ n = heat ν n) : μ = ν := by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  have hp : f.toContinuousMap ∈ closure
      (polynomialFunctions (Set.Icc (0:ℝ) 1) : Set C(Band,ℝ)) :=
    continuousMap_mem_polynomialFunctions_closure 0 1 f.toContinuousMap
  have q : (polynomialFunctions (Set.Icc (0:ℝ) 1) : Set C(Band,ℝ)) ⊆
      {g : C(Band,ℝ) | (∫ x, g x ∂(μ:Measure Band)) = ∫ x, g x ∂(ν:Measure Band)} := by
    rintro g ⟨p, _, rfl⟩
    exact band_polynomial h p
  exact closure_minimal q (isClosed_eq (band_cont μ) (band_cont ν)) hp

end Aux
end Charge

#print axioms Charge.Aux.heat_unique

end YMCS.Torus.WilsonLoop.Time
