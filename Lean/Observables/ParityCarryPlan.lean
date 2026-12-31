import ParityCarrySnap
/-!
# Fixed coordinates and uniform separation at every integration scale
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

variable (S : LadderScheme l τ 1) (r : Rule S.setup) (m : ℕ+) (hL : 0 < L)

include hL in
lemma run_pos (hg : 0 < g) : 0 < running (L:=L) m g :=
  mul_pos (geom m hL).distance_pos (by positivity)

include hL in
lemma run_small (hg : 0 < g) (small : L*g/4 ≤ 1) : running (L:=L) m g ≤ 1 := by
  have u : 2*fraction m ≤ 1 := by linarith [(geom m hL).short]
  refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (by positivity : 0 ≤ L*g/4) u).trans small)
  unfold running distance
  ring

include hL in
lemma all_gaps (hl : 32 ≤ l.val) (eq : r.c = decay S/6)
    {β : ℝ} (side : ∀ i, (((Cells.fine l M) i).val:ℝ) = L*g/4*β) :
    3*r.c*(running (L:=L) m g*(β/l.val)) ≤ (rateOut S.setup.s₂ - S.setup.s₂.r) *
      dist (scaledSite l (address (Cells.fine l M) (sites L (fraction m)).2 1))
        (scaledSite l (address (Cells.fine l M) (sites L (fraction m)).2 0)) := by
  have tall : 4 ≤ ((Cells.fine l M) 2).val :=
    (show 4 ≤ l.val by omega).trans (Nat.le_mul_of_pos_right _ (M 2).pos)
  have t := snapped_length hL m tall
  rw [side] at t
  change _ ≤ decay S * (|(1/(l.val:ℝ))| * Ward.Path.length _ _)
  rw [abs_of_pos (by positivity),eq]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (1/(l.val:ℝ)))) (decay_pos S hl).le)
  unfold running distance
  ring

def plan (hg : 0 < g) (small : L*g/4 ≤ 1) (hl : 32 ≤ l.val) (eq : r.c = decay S/6)
    {n : ℕ} (inside : Inner S.setup n) :
    Plan r (sites L (fraction m)).2 (running (L:=L) m g) (L*g/4) where
  hz := run_pos m hL hg
  small := run_small m hL hg small
  size := n
  inside := inside
  gap _ side _ := all_gaps S r m hL hl eq side

#print axioms all_gaps
#print axioms plan
end YMCS.Torus.ParityClover.Grid
end
