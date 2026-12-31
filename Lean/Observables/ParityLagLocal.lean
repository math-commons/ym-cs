import JetLagAgree
import ParityLagScale
/-!
# All explicit source choices lie in a fixed range about the separation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster Carry.Linked
variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    {P : Cluster.Controls} {v m : ℕ+} {j u w b : ℕ} {a : ℝ}

variable {S r hL}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)

variable (hu : b ≤ u) (hw : b ≤ w) {n : ℕ} (far : b+n ≤ w)
include far

theorem within (j : Fin (2*b)) :
    n ≤ (A.index hu hw j).val ∧
    (segment (A.h.n+1) (A.index hu hw j).val n).card = n ∧
    ∀ i ∈ segment (A.h.n+1) (A.index hu hw j).val n,
      w-(b+n) ≤ i.val ∧ i.val < w+b := by
  have p : (A.index hu hw j).val = w-b+j.val := rfl
  refine ⟨by omega,segment_size (A.index hu hw j).isLt.le (by omega),fun i e => ?_⟩
  have h := (in_segment i).mp e
  omega

/-- This keeps the entire physical path fixed, including the laws
and fields. It varies the representations of its coefficients. -/
theorem independent {q q' : t.Readings} {c c' : t.Expansions} {V V' : t.Views n}
    (a : ∀ j, q (A.index hu hw j) = q' (A.index hu hw j))
    (x : ∀ j, ∀ e, V (A.index hu hw j) e = V' (A.index hu hw j) e)
    (d : ∀ i : Fin (A.h.n+1), w-(b+n) ≤ i.val → i.val < w+b → c i = c' i) :
    A.lagCoeff hu hw t q c V = A.lagCoeff hu hw t q' c' V' := by
  funext j
  obtain ⟨e,_,y⟩ := A.within hu hw far j
  unfold lagCoeff
  rw [t.agree_at _ e (c:=c) (c':=c') (fun i h => d i (y i h).1 (y i h).2)
    (a j) (x j e)]

#print axioms within
#print axioms independent
end Aligned
end YMCS.Torus.ParityClover.Grid
end
