import ParityProfileMesh
/-!
# One error tending to zero for all fixed shells and all permitted charts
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


namespace Profile
variable {S r hL} {hg : 0 < g}

namespace Datum
variable (d : Datum S r hL hg v P u)

theorem account (hl : 2 < l.val) (small : L*g/4 ≤ 1) (b : ℕ) :
    |continuumOdd hL (separationIndex v l u) hg - subtotal d.terms b| ≤
      fineError S r P v g L u + bound l (coefficient r g) b := by
  have eq : subtotal d.terms b = ∑ j, d.A.bandSum d.t d.q d.c b j :=
    sum_congr rfl (fun j _ => d.A.shells d.t d.q d.c hl hg b j)
  have a := d.fine
  rw [abs_sub_comm] at a
  rw [eq]
  refine (abs_sub_le _ _ _).trans ((add_le_add a.le (d.A.compare d.t d.q d.c hg small b)).trans_eq ?_)
  unfold bound coefficient fineError
  ring

theorem term_price (hl : 2 < l.val) (small : L*g/4 ≤ 1) (b : ℕ) (j : Fin 3) :
    |d.terms b j| ≤ 3 * bound l (coefficient r g) b + fineError S r P v g L u := by
  refine (d.A.shell_price d.t d.q d.c hl hg small b j).trans ?_
  unfold bound coefficient fineError
  have ht : 0 < tolerance u := by unfold tolerance; positivity
  linarith only [ht]

theorem first (i : Fin 3) (hl : 2 < l.val) :
    d.terms 0 i = d.A.bandSum d.t d.q d.c 1 i := by
  have x := d.A.shells d.t d.q d.c hl hg 1 i
  simp only [sum_range_one] at x
  exact x

#print axioms account
#print axioms term_price
end Datum
end Profile
end YMCS.Torus.ParityClover.Grid
end
