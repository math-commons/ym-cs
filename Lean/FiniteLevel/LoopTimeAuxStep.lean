import LoopTimeAuxContinuity
/-!
# The reordered regular step as two shears around a positive spin layer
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

open WilsonSlice

def insertedStep (B C W : Mat I) (v w : Matrix (X I) Unit ℂ) (u : Matrix Unit (X I) ℂ) :=
  exterior (downShear (-u)) * exterior (upShear (-v)) * spinLink W * sheet B C *
    exterior (upShear w)

lemma factor_step {B : Mat I} (C W : Mat I) (v w : Matrix (X I) Unit ℂ)
    (u : Matrix Unit (X I) ℂ) (e : Even (Fintype.card I)) (d : W.det = 1) (h : IsUnit B) :
    (WilsonSlice.pivot B C W).det • exterior (extendedT (advance B C W) v w u) =
      insertedStep B C W v w u := by
  rw [WilsonSlice.prefactor _ _ _ d,e.neg_one_pow,one_mul,insertedStep,spinLink,sheet_factor C h,
    extendedT,advance,← pad_mul]
  simp only [ext_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

lemma bare_step (B C W : Mat I) :
    insertedStep B C W 0 0 0 = spinLink W * sheet B C := by
  have a : upShear (0 : Matrix (X I) Unit ℂ) = 1 := by simp [upShear]
  have b : downShear (0 : Matrix Unit (X I) ℂ) = 1 := by simp [downShear]
  simp only [insertedStep,neg_zero,a,b,ext_unit,Matrix.one_mul,Matrix.mul_one]

end Aux
end Charge

#print axioms Charge.Aux.factor_step
#print axioms Charge.Aux.bare_step

end YMCS.Torus.WilsonLoop.Time
