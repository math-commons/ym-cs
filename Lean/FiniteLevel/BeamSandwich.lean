import BeamCompact
/-!
# Two-sided finite-period bounds for a common positive measure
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

structure Fits (a : ℝ) (g : Aux.T n → ℝ) (μ : FiniteMeasure Band) : Prop where
  mass : heat μ 0 = g 0
  lower (t : Aux.T n) : 0 ≤ g t - heat μ (a*t.val)
  upper (t : Aux.T n) :
    n * (g t - heat μ (a*t.val)) ≤ t.val * g (Fin.last n)

lemma Table.fits (D : Table n) (b : 0 < a) {c : ℝ} (z : 0 ≤ c) :
    Fits (n:=n) a (fun t => c * D.sum t.val) (atoms D b c) := by
  refine ⟨?_,fun t => ?_,fun t => ?_⟩
  · have y := read_atoms D b z 0
    simpa only [Nat.cast_zero,mul_zero,Table.trim,pow_zero,mul_one,D.mass,Fin.val_zero] using y
  · rw [read_atoms D b z,← mul_sub]
    exact mul_nonneg z (D.shortfall (Nat.le_of_lt_succ t.isLt)).1
  · rw [read_atoms D b z,← mul_sub,mul_left_comm,mul_left_comm (t.val:ℝ),Fin.val_last]
    exact mul_le_mul_of_nonneg_left (D.shortfall (Nat.le_of_lt_succ t.isLt)).2 z

#print axioms Table.fits

end Beam
end YMCS.Torus.WilsonLoop.Time
