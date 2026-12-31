import JetSplitWindow
import ParityShadeSign
/-!
# The scaled odd error with only the five phase and incoming integrals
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


def phasePrice (r : Rule S.setup) (P : Controls) (g d : ℝ) :=
  splitCost r*(g/4)^2*d + P.rough*(g/4)^3*d^2

lemma phase_zero (g L : ℝ) :
    Tendsto (fun m => phasePrice S r P g (distance L (fraction m))) atTop (𝓝 0) := by
  have t := sep_limit L
  simpa only [phasePrice,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
    (t.const_mul (splitCost r*(g/4)^2)).add ((t.pow 2).const_mul (P.rough*(g/4)^3))

variable {S r hL}
namespace Aligned
variable (A : Aligned S r hL g v P u w)

abbrev Path := Linked r (sites L (fraction (separationIndex v l u))).2 S.rate₀
  (startingMark (g:=g) S r (separationIndex v l u) hL (meshIndex l w)) A.h

theorem path_exists : Nonempty A.Path := A.exactPath

variable (hu : b ≤ u) (hw : b ≤ w) (t : A.Path) (y : t.Readings)

def splitCoeff (i : Fin (2*b)) :=
  (y (A.index hu hw i)).total / distance L (fraction (separationIndex v l u))

theorem split_error (hl : 2 < l.val) (hg : 0 < g) :
    |scaled (separationIndex v l u) (meshIndex l w) g hL - ∑ i, A.splitCoeff hu hw t y i| ≤
      phasePrice S r P g (distance L (fraction (separationIndex v l u))) +
        outsideCost r*radius l b*(g/4) := by
  let m := separationIndex v l u
  let j := meshIndex l w
  let d := distance L (fraction m)
  have hd : 0 < d := (geom m hL).distance_pos
  have est := t.split_band y (run_pos m hL hg) (radius_pos l b).le
  rw [initial_value _ _ hL hg,window_eq S r hL hl hg A.h A.length A.endpt A.exactPath,
    middle_sum A.length hu hw] at est
  unfold splitCoeff
  rw [← Finset.sum_div]
  generalize hq : ∑ i : Fin (2*b), (y (A.index hu hw i)).total = q
  change |d * scaled m j g hL - ∑ i, (y (A.index hu hw i)).total| ≤ _ at est
  rw [hq] at est
  rw [show scaled m j g hL - q / d = (d * scaled m j g hL - q) / d by
    rw [sub_div,mul_div_cancel_left₀ _ hd.ne']]
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact est.trans_eq (by unfold d m running phasePrice; ring)

#print axioms split_error
end Aligned
end YMCS.Torus.ParityClover.Grid
end
