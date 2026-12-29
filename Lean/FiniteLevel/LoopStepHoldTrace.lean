import LoopStepHoldGap
/-!
# Even trace Hölder for uniformly normalized self-adjoint matrices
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

namespace Step
open Reference Vacuum.Forest

namespace Wind
open Interlace
open WilsonSlice (Mat)
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]
variable {P : Mat I → Prop} {X Y : Mat I} {n m : ℕ}

variable {L K : ℝ}
lemma pure (s : ∀ X, P X → Xᴴ = X)
    (u : 1 ≤ n) (f : 0 ≤ L) (b : ∀ A, P A → ‖A‖ ≤ L)
    (k : ∀ A, P A → ‖trace (A^(n+n))‖ ≤ K) (x : Run P (n+n) 0 X) :
    ‖trace X‖ ≤ K := by
  let S := {w : ℝ | ∃ Y, Run P (n+n) 0 Y ∧ w = ‖trace Y‖}
  let M := sSup S
  have a : S.Nonempty := ⟨_,X,x,rfl⟩
  have z : BddAbove S := by
    let g : Mat I →L[ℂ] ℂ := (Matrix.traceLinearMap I ℂ ℂ).toContinuousLinearMap
    refine ⟨‖g‖*(L^(n+n)*‖(1:Mat I)‖),?_⟩
    rintro w ⟨Y,y,rfl⟩
    exact (g.le_opNorm Y).trans (mul_le_mul_of_nonneg_left (y.bound f b) (norm_nonneg _))
  have p (Y) (y : Run P (n+n) 0 Y) : ‖trace Y‖ ≤ M :=
    le_csSup z ⟨Y,y,rfl⟩
  refine (p _ x).trans ?_
  have w : M ≤ M-(M-K)/2^(n-1+1) := by
    refine csSup_le a ?_
    rintro w ⟨Y,y,rfl⟩
    rw [show n+n=(n+n-1)+1 by omega] at y
    cases y with
    | @step A B _ _ h r =>
      have d := gap s h p (k _ h) (m:=1) (d:=n-1) (by omega) (by omega) r
      simpa only [pow_one] using le_sub_iff_add_le.mpr d
  by_contra! e
  have t : 0 < (M-K)/2^(n-1+1) := div_pos (sub_pos.mpr e) (by positivity)
  linarith

end Wind
end Step

#print axioms Step.Wind.pure

end YMCS.Torus.WilsonLoop.Time
