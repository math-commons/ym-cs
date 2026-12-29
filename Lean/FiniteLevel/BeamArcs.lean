import BeamReflect
/-!
# Reversing a channel exchanges its endpoint measures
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

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]


open scoped ENNReal NNReal BoundedContinuousFunction
variable {n : ℕ} {a : ℝ}

namespace Channel

variable (C : Channel n)
def arc (j : Aux.T n) := C.value (if C.backward then j.rev else j)

lemma arc_upper (j : Aux.T n) : C.arc j ≤ 12 := C.upper _

theorem arc_law (b : 0 < a) :
    ∃ μ, Fits a C.arc μ := by
  unfold arc
  by_cases h : C.backward = true
  · have d := (reverseModel C.dates C.spin C.site (zero_le_one.trans C.weak)
      C.copies).flipped (real_norm C.even C.weak (C.copies+1)) b
    simp only [value,sample,h,if_true]
    exact d
  · simp only [if_neg h]
    exact C.spectral b

end Channel

#print axioms Channel.arc_law

end Beam
end YMCS.Torus.WilsonLoop.Time
