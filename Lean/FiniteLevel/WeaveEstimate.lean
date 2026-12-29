import WeaveScale
/-!
# Unmarked thermal trace bounds arbitrary covered letters with arbitrary endpoint factors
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

namespace Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]
variable [DecidableEq I] {A B C V : Mat I} {i j m n : ℕ}


theorem estimate {T : Mat I} (p : T.PosSemidef) (L R F : Fin n → Mat I)
    (a : ∀ i, Covers T (F i)) :
    ‖trace (rprod (fun i => L i * F i * R i))‖ ≤
    (∏ i, ‖L i‖ * ‖R i‖) * ‖trace (T^n)‖ := by
  obtain ⟨C,x,e⟩ := factors L R F a
  rw [e,trace_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (x.cover p) (by positivity)

#print axioms estimate

end Interlace
end YMCS.Torus.WilsonLoop.Time
