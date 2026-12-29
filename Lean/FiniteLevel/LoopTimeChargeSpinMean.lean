import LoopTimeChargeSpinLift
/-!
# A finite positive matrix gives the normalized conjugacy average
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

def spinEffect (m : ℕ) (g : SU) :=
  (liftSpin m g)ᴴ * Matrix.single 0 0 1 * liftSpin m g

def spinMean (m : ℕ) := ∫ g, spinEffect m g ∂haar

lemma spin_effect_cont (m : ℕ) : Continuous (spinEffect m) :=
  ((spin_lift_cont m).matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
    (spin_lift_cont m)

lemma spin_mean_positive (m : ℕ) : (spinMean m).PosSemidef := by
  have p : (Matrix.single 0 0 1 : Mat (Spin m)).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self (Matrix.single 0 0 1 : Mat (Spin m))
  exact average_pos haar (spin_effect_cont m) (fun _ => p.conjTranspose_mul_mul_same _)

lemma spin_trace (m : ℕ) (g : SU) :
    trace (spinMean m * liftSpin m g) = character m g := by
  rw [spinMean,← right haar _ (spin_effect_cont m),Strip.mean_trace
    (intm _ ((spin_effect_cont m).matrix_mul continuous_const)),character]
  apply integral_congr_ae
  filter_upwards with h
  rw [← spin_entry,conjugate,spin_mul,spin_mul,spin_inv,spinEffect]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (liftSpin m h)ᴴ,Matrix.mul_assoc,trace_single_mul,one_smul,
    Matrix.mul_assoc]

end Charge

#print axioms Charge.spin_effect_cont
#print axioms Charge.spin_mean_positive
#print axioms Charge.spin_trace

end YMCS.Torus.WilsonLoop.Time
