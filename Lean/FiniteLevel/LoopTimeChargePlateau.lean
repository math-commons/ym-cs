import LoopTimeChargeReach
/-!
# A nonzero initial vector forces early stabilization in a finite stationary space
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

omit [CompleteSpace E] in
theorem stabilize {D : Submodule ℂ E} [FiniteDimensional ℂ D]
    (p : x ≠ 0) (d : Module.finrank ℂ D ≤ r)
    (h : sector B x r ≤ D) : ∃ n < r, sector B x n = sector B x (n+1) := by
  have localDim (j : ℕ) (a : j ≤ r) : FiniteDimensional ℂ (sector B x j) := by
    let u := (mono B x a).trans h
    exact FiniteDimensional.of_injective (Submodule.inclusion u) (Submodule.inclusion_injective u)
  by_contra! q
  have z (j : ℕ) (a : j ≤ r) : j < Module.finrank ℂ (sector B x j) := by
    induction j with
    | zero =>
      haveI := localDim 0 a
      apply Module.finrank_pos_iff_exists_ne_zero.mpr
      exact ⟨⟨x,start B x 0⟩,fun e => p (congrArg Subtype.val e)⟩
    | succ j ih =>
      haveI := localDim (j+1) a
      have e := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (mono B x (Nat.le_succ j)) (q j a))
      exact (Nat.succ_le_of_lt (ih (by omega))).trans_lt e
  exact (Nat.not_lt_of_le ((Submodule.finrank_mono h).trans d)) (z r le_rfl)

end Reach
end Charge

#print axioms Charge.Reach.stabilize

end YMCS.Torus.WilsonLoop.Time
