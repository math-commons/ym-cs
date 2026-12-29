import LoopTimeChargeAdd
/-!
# Identifying lattice power products with discrete tapes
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

def sampled (G : Grid I) (k i : ℕ) (t : ℝ≥0) (P Q : Polynomial ℂ) (j : I) :=
  moment (G.beta j) k (G.loops j i) 0 (G.round j t) P Q

lemma read_pow (D : ℕ → Spatial N) (i n : ℕ) (s : ℤ) (U : Field N) :
    Time.read D (List.replicate n (s,i)) U = (insertion (D i) s).fn U ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih,pow_succ']

lemma sampled_monomial (G : Grid I) (k i n m : ℕ) (t : ℝ≥0) (a b : ℂ) (j : I) :
    sampled G k i t (Polynomial.monomial n a) (Polynomial.monomial m b) j =
      conj a * b * G.thermal k (pairs i n m t) j := by
  rw [sampled,moment,Grid.thermal,Grid.sample,Time.moment,← expect_scale]
  apply congrArg
  funext U
  have z : G.round j 0 = 0 := by simp [Grid.round]
  simp only [pairs,retime,List.map_append,List.map_replicate,read_append,read_pow,
    z,Int.cast_zero,reading,eval_monomial,map_mul,map_pow,insertion_real]
  ring

end Charge

#print axioms Charge.read_pow
#print axioms Charge.sampled_monomial

end YMCS.Torus.WilsonLoop.Time
