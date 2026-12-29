import LoopTimeChargeMotionTest
/-!
# Word spans for compressed operators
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

namespace Reach
open CommonTime
variable {ι : Type} (B : ι → E →L[ℂ] E) (x : E) {r n : ℕ}

def act : List ι → E
  | [] => x
  | i :: w => B i (act w)

def sector (n : ℕ) : Submodule ℂ E :=
  Submodule.span ℂ {v | ∃ w : List ι, w.length ≤ n ∧ act B x w = v}

omit [CompleteSpace E] in
lemma start (n : ℕ) : x ∈ sector B x n :=
  Submodule.subset_span ⟨[],Nat.zero_le n,rfl⟩

omit [CompleteSpace E] in
lemma mono : Monotone (sector B x) := by
  intro n m h
  apply Submodule.span_mono
  rintro _ ⟨w,p,rfl⟩
  exact ⟨w,p.trans h,rfl⟩

omit [CompleteSpace E] in
lemma next (i : ι) : sector B x n ≤ (sector B x (n+1)).comap (B i).toLinearMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,p,rfl⟩
  exact Submodule.subset_span ⟨i::w,Nat.succ_le_succ p,rfl⟩

end Reach

end Charge

#print axioms Charge.Reach.start
#print axioms Charge.Reach.mono
#print axioms Charge.Reach.next

end YMCS.Torus.WilsonLoop.Time
