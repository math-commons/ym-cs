import LoopTimeChargeSampled
/-!
# All two-polynomial correlation limits on the common filter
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

theorem polynomial_limit (h : G.HasLimit f k S) (i : ℕ) (t : ℝ≥0) (P Q : Polynomial ℂ) :
    Tendsto (sampled G k i t P Q) f
      (𝓝 ⟪vector A i P,A.flow.T t (vector A i Q)⟫_ℂ) := by
  induction P using Polynomial.induction_on' with
  | add P R u v =>
    rw [vector_add,inner_add_left]
    exact (u.add v).congr fun _ => (moment_add_left _ _ _ _ _ _ _ _).symm
  | monomial n a =>
    induction Q using Polynomial.induction_on' with
    | add Q R u v =>
      rw [vector_add,map_add,inner_add_right]
      exact (u.add v).congr fun _ => (moment_add_right _ _ _ _ _ _ _ _).symm
    | monomial m b =>
      rw [vector_monomial,vector_monomial,map_smul,inner_smul_left,inner_smul_right,
        pow_overlap,← mul_assoc]
      exact ((h.all _).const_mul _).congr fun j => (sampled_monomial G k i n m t a b j).symm

end Charge

#print axioms Charge.polynomial_limit

end YMCS.Torus.WilsonLoop.Time
