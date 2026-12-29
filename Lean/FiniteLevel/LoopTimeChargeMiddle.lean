import LoopTimeChargeRowCeiling
/-!
# A polynomial insertion between arbitrary reconstructed histories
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

def many (i : ℕ) (x : History) (n : ℕ) : History :=
  ⟨List.replicate n ((0:ℝ),i) ++ x.word,by
    intro p h
    rcases List.mem_append.mp h with y|y
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp y
      exact le_rfl
    exact x.forward p y⟩

lemma many_power (i : ℕ) (x : History) (n : ℕ) :
    (A.M i ^ n) (A.state x) = A.state (many i x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change A.M i ((A.M i ^ n) _) = _
    rw [ih,A.insert]
    simp only [many,List.replicate_succ,List.cons_append]
    rfl

def middle (i n : ℕ) (x y : History) :=
  reverse x.word ++ List.replicate n ((0:ℝ),i) ++ y.word

lemma many_overlap (i n : ℕ) (x y : History) :
    ⟪A.state x,(A.M i ^ n) (A.state y)⟫_ℂ = S (middle i n x y) := by
  rw [many_power,A.basis.inner]
  simp only [overlap,middle,many,List.append_assoc]

end Charge

#print axioms Charge.many_power
#print axioms Charge.many_overlap

end YMCS.Torus.WilsonLoop.Time
