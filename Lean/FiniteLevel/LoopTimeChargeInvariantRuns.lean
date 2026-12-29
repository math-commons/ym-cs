import LoopTimeChargeInvariantLetters
/-!
# A stationary invariant letter space contains every projected history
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
variable [f.NeBot] (h : G.HasLimit f k S) (a : OnlyWinds G f) (v : Cubic G)
include h a v

theorem invariant_runs (i : ℕ) (V : Submodule ℂ (Active A))
    (z : ground A ∈ V) (s : V ≤ static (reduced A.flow))
    (u : ∀ m : Fin (2*k), ∀ y ∈ V, letter A i m y ∈ V) (w : Sequence) (n : ℕ) :
    Transfer.project A.flow ((A.M i ^ n) (A.run w)) ∈ V := by
  have blocks (p : ℕ) (y : Active A) (d : y ∈ V) :
      Transfer.project A.flow ((A.M i ^ p) y) ∈ V := by
    have b := invariant_letters A h a v i V u y d (X^p)
    change compress A.flow (operator A i (X^p)) y ∈ V at b
    rwa [compress_apply,operator,map_pow,aeval_X] at b
  induction w generalizing n with
  | nil =>
    have d := blocks n (ground A) z
    rw [ground,project_mem _ (invariant_mem _ A.fixed)] at d
    exact d
  | cons p w ih =>
    obtain ⟨t,j⟩ := p
    rw [Model.run,label_eq A h a j i]
    rcases eq_or_ne t 0 with r|r
    · rw [r,A.flow.start]
      simpa only [pow_succ,mul_apply_eq_comp] using ih (n+1)
    have q := ih 1
    rw [pow_one] at q
    have eq := (invariant_reduced _ _).mp ((static_iff _ _).mp (s q)) t
    rw [propagate_project _ (pos_of_ne_zero r)] at eq
    rw [eq]
    exact blocks n _ q

end Charge

#print axioms Charge.invariant_runs

end YMCS.Torus.WilsonLoop.Time
