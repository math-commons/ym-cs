import LoopTimeChargeMiddle
/-!
# Polynomial readings at a central time plane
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

def middleSample (G : Grid I) (k i : ℕ) (x y : History) (P : Polynomial ℂ) (j : I) :=
  expectation (G.beta j) k (fun U => reading (G.loops j i) 0 P U *
    Time.read (G.loops j) (retime (G.round j) (reverse x.word ++ y.word)) U)

lemma middle_add (G : Grid I) (k i : ℕ) (x y : History) (P Q : Polynomial ℂ) (j : I) :
    middleSample G k i x y (P+Q) j =
      middleSample G k i x y P j + middleSample G k i x y Q j := by
  simp only [middleSample,reading,eval_add,add_mul]
  apply expect_add
  · exact (reading_cont _ _ _).mul (read_cont _ _)
  exact (reading_cont _ _ _).mul (read_cont _ _)

lemma middle_monomial (G : Grid I) (k i : ℕ) (x y : History) (n : ℕ) (a : ℂ) (j : I) :
    middleSample G k i x y (Polynomial.monomial n a) j =
      a * G.thermal k (middle i n x y) j := by
  rw [middleSample,Grid.thermal,Grid.sample,Time.moment,← expect_scale]
  apply congrArg
  funext U
  have z : G.round j 0 = 0 := by simp [Grid.round]
  simp only [middle,retime,List.map_append,List.map_replicate,read_append,read_pow,
    z,Int.cast_zero,reading,eval_monomial]
  ring

end Charge

#print axioms Charge.middle_add
#print axioms Charge.middle_monomial

end YMCS.Torus.WilsonLoop.Time
