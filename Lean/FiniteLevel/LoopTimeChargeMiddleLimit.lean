import LoopTimeChargeMiddleSample
/-!
# Pass arbitrary central polynomial insertions to the common model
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

lemma apply_mono (i n : ℕ) (a : ℂ) (x : E) :
    operator A i (Polynomial.monomial n a) x = a • ((A.M i ^ n) x) := by
  rw [operator,← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X]
  change (algebraMap ℂ (E →L[ℂ] E) a) ((A.M i ^ n) x) = _
  rw [Algebra.algebraMap_eq_smul_one,_root_.smul_apply]
  rfl

theorem middle_limit (h : G.HasLimit f k S) (i : ℕ) (x y : History) (P : Polynomial ℂ) :
    Tendsto (middleSample G k i x y P) f
      (𝓝 ⟪A.state x,operator A i P (A.state y)⟫_ℂ) := by
  induction P using Polynomial.induction_on' with
  | add P Q a b =>
    rw [show operator A i (P+Q) = operator A i P + operator A i Q from map_add _ _ _,
      _root_.add_apply,inner_add_right]
    exact (a.add b).congr fun j => (middle_add _ _ _ _ _ _ _ j).symm
  | monomial n a =>
    rw [apply_mono,inner_smul_right,many_overlap]
    exact ((h.all _).const_mul _).congr fun j => (middle_monomial G k i x y n a j).symm

end Charge

#print axioms Charge.apply_mono
#print axioms Charge.middle_limit

end YMCS.Torus.WilsonLoop.Time
