import LoopTimeChargeCeiling
import LoopTimeInsertion
/-!
# Repeated contours and polynomial powers in a reconstructed model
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

def repeated (i n : ℕ) : History :=
  ⟨List.replicate n ((0:ℝ),i), by intro x h; obtain ⟨_,rfl⟩ := List.mem_replicate.mp h; exact le_rfl⟩

lemma pow_state (i n : ℕ) :
    (A.M i ^ n) A.vacuum = A.state (repeated i n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change A.M i ((A.M i ^ n) A.vacuum) = _
    rw [ih,A.insert]
    unfold repeated
    simp only [List.replicate_succ]
    rfl

def pairs (i n m : ℕ) (t : ℝ) : Tape ℝ :=
  List.replicate n (0,i) ++ List.replicate m (t,i)

lemma pow_overlap (i n m : ℕ) (t : ℝ≥0) :
    ⟪(A.M i ^ n) A.vacuum,A.flow.T t ((A.M i ^ m) A.vacuum)⟫_ℂ =
      S (pairs i n m t) := by
  rw [pow_state,pow_state,A.shift,A.basis.inner]
  simp [overlap,reverse,later,move,retime,repeated,pairs]

end Charge

#print axioms Charge.pow_state
#print axioms Charge.pow_overlap

end YMCS.Torus.WilsonLoop.Time
