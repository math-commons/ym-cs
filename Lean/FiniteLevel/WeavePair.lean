import WeavePivot
/-!
# Replace every covered letter by two copies of the same square root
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


variable {T : Mat I} {s : ℕ}

lemma Run.pairs (a : Run (Covers T) n s A) (p : T.PosDef) :
    Run (fun X => X = CFC.sqrt T) (n+n) (s+n) A := by
  induction a with
  | empty => exact .empty
  | @step X Y n s h _ ih =>
    obtain ⟨V,v,rfl⟩ := h.split p
    rw [Matrix.mul_assoc,Matrix.mul_assoc,
      show n+1+(n+1) = n+n+1+1 by omega]
    exact .step rfl (.mark v (.step rfl ih))
  | @mark V X n s v _ ih =>
    rw [show s+1+n = s+n+1 by omega]
    exact .mark v ih

theorem Run.strict (a : Run (Covers T) n s A) (p : T.PosDef) :
    ‖trace A‖ ≤ ‖trace (T^n)‖ := by
  refine (a.pairs p).contract ?_ (norm_nonneg (CFC.sqrt T)) ?_ ?_
  · rintro _ rfl
    exact (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg T)).isHermitian
  · rintro _ rfl
    exact le_rfl
  · intro X x
    rw [copies x,show n+n=2*n by omega,pow_mul,sq,
      CFC.sqrt_mul_sqrt_self T (nonneg_iff_posSemidef.mpr p.posSemidef)]

#print axioms Run.pairs
#print axioms Run.strict

end Interlace
end YMCS.Torus.WilsonLoop.Time
