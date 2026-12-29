import LoopTimeChargeStatic
/-!
# Time-zero character states are total at zero level in the pure winding limit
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
variable [f.NeBot] (h : G.HasLimit f 0 S) (a : OnlyWinds G f) (v : Cubic G)
include h a v

theorem reduce_word (i : ℕ) (w : Sequence) :
    ∃ (n : ℕ) (c : ℂ), A.run w = c • ((A.M i ^ n) A.vacuum) := by
  induction w with
  | nil => exact ⟨0,1,(one_smul ℂ _).symm⟩
  | cons p w ih =>
    obtain ⟨t,j⟩ := p
    rcases eq_or_ne t 0 with r|r
    · obtain ⟨n,c,y⟩ := ih
      refine ⟨n+1,c,?_⟩
      rw [Model.run,r,A.flow.start,y,label_eq A h a j i,map_smul,pow_succ']
      rfl
    obtain ⟨c,z⟩ := vacuum_only A h a v
      ⟨_,in_support A.flow (pos_of_ne_zero r) (A.M j (A.run w))⟩
    refine ⟨0,c,?_⟩
    have y := congrArg Subtype.val z
    rw [Submodule.coe_smul,project_mem _ (invariant_mem _ A.fixed)] at y
    exact y.symm

theorem mode_dense (i : ℕ) :
    Dense (Submodule.span ℂ (Set.range (modeVector A i)) : Set E) := by
  refine A.cyclic.mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨w,rfl⟩
  obtain ⟨n,c,z⟩ := reduce_word A h a v i w
  rw [z]
  apply Submodule.smul_mem
  have q : (ContinuousLinearMap.id ℂ E) (vector A i (X^n)) ∈
      Submodule.span ℂ (Set.range (modeVector A i)) :=
    cheb_span A (ContinuousLinearMap.id ℂ E) i (D:=Submodule.span ℂ (Set.range (modeVector A i))) (fun r => Submodule.subset_span ⟨r,rfl⟩) _
  simpa [vector,operator] using q

end Charge

#print axioms Charge.reduce_word
#print axioms Charge.mode_dense

end YMCS.Torus.WilsonLoop.Time
