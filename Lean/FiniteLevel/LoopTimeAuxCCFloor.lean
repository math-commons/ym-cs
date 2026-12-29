import LoopTimeAuxCCThermal
/-!
# A single finite date lower bound propagates with no error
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

def jointArc (c : Cube n) (j : T n) :=
  2 * (c.pick (true,false)).arc j + 3 * (c.pick (false,false)).arc j

lemma joint_zero (c : Cube n) : jointArc c 0 = 2 := by
  have y := c.balance
  simp only [Beam.total,← pair_arc] at y
  unfold jointArc
  linarith

lemma single_tangent (c : Cube n) (p : Bool) {r : ℝ} (hr : 0 ≤ r) (j : T n) :
    tangent (c.pick (p,false)).arc r j := by
  exact tangent_limit (modeled (N:=fun _ => c.side) c.size p 0 (zero_le_one.trans c.weak) c.copies)
    (real_norm c.even c.weak (c.copies+1)) hr j

theorem joint_tangent (c : Cube n) {r : ℝ} (hr : 0 ≤ r) (j : T n) :
    tangent (jointArc c) r j := by
  have a := single_tangent c true hr j
  have b := single_tangent c false hr j
  unfold tangent at *
  unfold jointArc
  linarith

theorem joint_floor (c : Cube n) {r : ℝ} (hr : 0 ≤ r) (h : 2*r ≤ jointArc c (cyc n 1)) (j : T n) :
    2*r^j.val ≤ jointArc c j := by
  have a := joint_tangent c hr j
  unfold tangent at a
  rw [joint_zero,mul_comm r 2] at a
  have b := mul_nonneg (show 0 ≤ (j.val:ℝ)*r^(j.val-1) by positivity) (sub_nonneg.mpr h)
  linarith

end Aux
end Charge

#print axioms Charge.Aux.joint_zero
#print axioms Charge.Aux.single_tangent
#print axioms Charge.Aux.joint_tangent
#print axioms Charge.Aux.joint_floor

end YMCS.Torus.WilsonLoop.Time
