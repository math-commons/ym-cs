import LoopTimeChargeInto
/-!
# Full off-band and stabilization identities for arbitrary propagating vectors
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

theorem band_pair (i : ℕ) {r n : ℕ} (l : r+2*k < n)
    (x y : Transfer.support A.flow) :
    ⟪modeOp A i r x,modeOp A i n y⟫_ℂ = 0 := by
  induction r generalizing n with
  | zero =>
    have z := (Submodule.mem_orthogonal _ _).mp x.property _
      (mode_into_contact A h a v i (m:=n) (by omega) y)
    rw [op_zero,← inner_conj_symm]
    exact (congrArg (starRingEnd ℂ) z).trans (map_zero _)
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [mode_interchange A h a v i (by omega),ih (by omega)]

theorem op_stabilizes (i : ℕ) (l : k ≤ m) (x : Transfer.support A.flow) :
    ‖modeOp A i (m+1) x‖ = ‖modeOp A i m x‖ := by
  have q := congrArg Complex.re (mode_interchange A h a v i (r:=m) (n:=m) (by omega) x x)
  simp only [← RCLike.re_to_complex,inner_self_eq_norm_sq] at q
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp q

end Charge

#print axioms Charge.band_pair
#print axioms Charge.op_stabilizes

end YMCS.Torus.WilsonLoop.Time
