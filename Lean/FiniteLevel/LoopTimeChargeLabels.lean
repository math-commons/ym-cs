import LoopTimeChargeOperatorRank
import LoopTimePackets
/-!
# Repeated labels for the same winding yield the same full operator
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
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}

open Transfer
variable [f.NeBot] (h : G.HasLimit f k S) (a : OnlyWinds G f) 
include h a

theorem label_eq (i j : ℕ) : A.M i = A.M j := by
  apply ContinuousLinearMap.ext_on A.basis.total
  rintro _ ⟨y,rfl⟩
  apply A.basis.ext
  intro x
  rw [← inner_conj_symm,← inner_conj_symm _ (A.state x)]
  have q := tendsto_nhds_unique_of_eventuallyEq
    (middle_limit A h i x y X) (middle_limit A h j x y X)
    (show middleSample G k i x y X =ᶠ[f] middleSample G k j x y X by
      filter_upwards [a i,a j] with r b c
      rw [middleSample,middleSample,b,c])
  simp only [operator,aeval_X] at q
  exact congrArg _ q

theorem block_eq (i : ℕ) (w : List ℕ) :
    A.block w = operator A i (X ^ w.length) := by
  simp only [operator,map_pow,aeval_X]
  induction w with
  | nil => rfl
  | cons j w ih =>
    change A.M j * A.block w = _
    rw [ih,label_eq A h a j i,List.length_cons,pow_succ']

end Charge

#print axioms Charge.label_eq
#print axioms Charge.block_eq

end YMCS.Torus.WilsonLoop.Time
