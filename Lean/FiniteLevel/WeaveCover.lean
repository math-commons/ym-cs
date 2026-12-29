import WeavePair
/-!
# The sharp trace estimate for arbitrary periods, including singular pivots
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

namespace Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]
variable [DecidableEq I] {A B C V : Mat I} {i j m n : ℕ}


variable {T S : Mat I} {s : ℕ}

lemma Run.raise (a : Run (Covers T) n s A) (p : S.PosSemidef) :
    Run (Covers (S+T)) n s A := by
  induction a with
  | empty => exact .empty
  | step h _ ih => exact .step (h.raise p) ih
  | mark h _ ih => exact .mark h ih

theorem Run.cover (a : Run (Covers T) n s A) (p : T.PosSemidef) :
    ‖trace A‖ ≤ ‖trace (T^n)‖ := by
  let f (r : ℝ) := ‖trace ((r • (1:Mat I) + T)^n)‖
  have c : Continuous f := by
    unfold f
    exact (((continuous_id.smul continuous_const).add continuous_const).pow n).matrix_trace.norm
  have b : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖trace A‖ ≤ f r := by
    filter_upwards [self_mem_nhdsWithin] with r h
    have d : (r • (1:Mat I)).PosDef := PosDef.one.smul (show 0 < r from h)
    exact (a.raise d.posSemidef).strict (d.add_posSemidef p)
  simpa [f] using ge_of_tendsto (c.continuousWithinAt (s:=Set.Ioi 0) (x:=0)) b

#print axioms Run.raise
#print axioms Run.cover

end Interlace
end YMCS.Torus.WilsonLoop.Time
