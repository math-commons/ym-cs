import LoopTimeChargeVector
/-!
# Bilinearity over signed finite-volume observations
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

variable (β : ℝ) (k : ℕ) (B : Spatial N) (s t : Stamp N)
variable (P Q R : Polynomial ℂ)

lemma expect_add {f g : Field N → ℂ} (u : Continuous f) (v : Continuous g) :
    expectation β k (fun U => f U + g U) = expectation β k f + expectation β k g := by
  have a : Continuous (fun U => density β k U * f U) := (density_continuous _ _).mul u
  have b : Continuous (fun U => density β k U * g U) := (density_continuous _ _).mul v
  unfold expectation
  simp only [mul_add]
  rw [integral_add (a.integrable_of_hasCompactSupport (.of_compactSpace _))
    (b.integrable_of_hasCompactSupport (.of_compactSpace _)),add_div]

lemma moment_add_left :
    moment β k B s t (P+Q) R = moment β k B s t P R + moment β k B s t Q R := by
  simp only [moment,reading,eval_add,map_add,add_mul]
  apply expect_add
  · exact (Complex.continuous_conj.comp (reading_cont _ _ _)).mul (reading_cont _ _ _)
  exact (Complex.continuous_conj.comp (reading_cont _ _ _)).mul (reading_cont _ _ _)

lemma moment_add_right :
    moment β k B s t P (Q+R) = moment β k B s t P Q + moment β k B s t P R := by
  simp only [moment,reading,eval_add,mul_add]
  apply expect_add
  · exact (Complex.continuous_conj.comp (reading_cont _ _ _)).mul (reading_cont _ _ _)
  exact (Complex.continuous_conj.comp (reading_cont _ _ _)).mul (reading_cont _ _ _)

end Charge

#print axioms Charge.expect_add
#print axioms Charge.moment_add_left
#print axioms Charge.moment_add_right

end YMCS.Torus.WilsonLoop.Time
