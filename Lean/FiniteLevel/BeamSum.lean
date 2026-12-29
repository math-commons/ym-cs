import BeamRound
import LoopTimeAuxCCSum
/-!
# The two forward spins alone have total weighted mass two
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


variable {m : ℕ → ℕ} {a : ℕ → ℝ} {B : ∀ i, Cube (m i)}

variable {φ : ℕ → ℕ} {ν : Label → FiniteMeasure Band}

lemma Cube.forward {n : ℕ} (C : Cube n) :
    2*(C.pick (true,false)).arc 0+3*(C.pick (false,false)).arc 0=2 := by
  have h := congrArg Complex.re (first_sum C.size C.even C.weak C.copies 0)
  norm_num [Complex.mul_re] at h
  exact h

theorem Joint.forward (z : Joint B a φ ν) :
    2*heat (ν (true,false)) 0+3*heat (ν (false,false)) 0=2 := by
  have u := ((z.at_zero (true,false)).const_mul 2).add
    ((z.at_zero (false,false)).const_mul 3)
  exact tendsto_nhds_unique u (tendsto_const_nhds.congr (fun i => (B (φ i)).forward.symm))

theorem Joint.forward_floor (z : Joint B a φ ν) :
    2/5 ≤ heat (ν (true,false)) 0 ∨ 2/5 ≤ heat (ν (false,false)) 0 := by
  by_contra! h
  linarith [z.forward,h.1,h.2]

#print axioms Cube.forward
#print axioms Joint.forward
#print axioms Joint.forward_floor

end Beam
end YMCS.Torus.WilsonLoop.Time
