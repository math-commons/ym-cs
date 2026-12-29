import LoopTimeChargeScalar
/-!
# All projected chronological states are scalar multiples of the vacuum at level zero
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

theorem scalar_words (w : Sequence) (n : ℕ) :
    ∃ c : ℂ, Transfer.project A.flow ((A.M 0 ^ n) (A.run w)) =
      c • Transfer.project A.flow A.vacuum := by
  induction w generalizing n with
  | nil => exact scalar_powers A h a v 0 n
  | cons p w ih =>
    obtain ⟨t,i⟩ := p
    rw [Model.run,label_eq A h a i 0]
    rcases eq_or_ne t 0 with r|r
    · rw [r,A.flow.start]
      simpa only [pow_succ,mul_apply_eq_comp] using ih (n+1)
    obtain ⟨c,z⟩ := ih 1
    rw [pow_one] at z
    have q := propagate_project A.flow (pos_of_ne_zero r) (A.M 0 (A.run w))
    rw [z,Submodule.coe_smul,map_smul,project_mem _ (invariant_mem _ A.fixed),
      A.fixed] at q
    obtain ⟨d,b⟩ := scalar_powers A h a v 0 n
    rw [← q,map_smul,map_smul,b,smul_smul]
    exact ⟨_,rfl⟩

theorem scalar_run (w : Sequence) :
    Transfer.project A.flow (A.run w) ∈
      Submodule.span ℂ {Transfer.project A.flow A.vacuum} := by
  obtain ⟨c,p⟩ := scalar_words A h a v w 0
  exact Submodule.mem_span_singleton.mpr ⟨c,p.symm⟩

end Charge

#print axioms Charge.scalar_words
#print axioms Charge.scalar_run

end YMCS.Torus.WilsonLoop.Time
