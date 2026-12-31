import ParityRefineOrigin
import JetRefineFirst
/-!
# The propagated coefficients on the physical clover grid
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

def probePrice (r : Rule S.setup) (P : Controls) (g d : ℝ) :=
  splitCost r*(g/4)^2*d + (P.rough + 2*probeCost r)*(g/4)^3*d^2

lemma probe_zero (g L : ℝ) :
    Tendsto (fun m => probePrice S r P g (distance L (fraction m))) atTop (𝓝 0) := by
  have t := sep_limit L
  simpa only [probePrice,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
    (t.const_mul (splitCost r*(g/4)^2)).add ((t.pow 2).const_mul ((P.rough + 2*probeCost r)*(g/4)^3))

variable {S r hL}
namespace Aligned
variable (A : Aligned S r hL g v P u w)

variable (hu : b ≤ u) (hw : b ≤ w) (t : A.Path) (y : t.Readings) (c : t.Expansions)

def probeCoeff (i : Fin (2*b)) :=
  t.responseAt y c (A.index hu hw i) / distance L (fraction (separationIndex v l u))

theorem probe_error (hl : 2 < l.val) (hg : 0 < g) (small : L*g/4 ≤ 1) :
    |scaled (separationIndex v l u) (meshIndex l w) g hL - ∑ i, A.probeCoeff hu hw t y c i| ≤
      probePrice S r P g (distance L (fraction (separationIndex v l u))) +
        outsideCost r*radius l b*(g/4) := by
  let m := separationIndex v l u
  let j := meshIndex l w
  let d := distance L (fraction m)
  have hd : 0 < d := (geom m hL).distance_pos
  have est := t.window_error y c (A.empty t) (run_small m hL hg small) (radius_pos l b).le
  simp_rw [t.response_eq y c (A.real_start t)] at est
  rw [initial_value _ _ hL hg,window_eq S r hL hl hg A.h A.length A.endpt A.exactPath,
    middle_sum A.length hu hw] at est
  unfold probeCoeff
  rw [← Finset.sum_div]
  generalize hq : ∑ i : Fin (2*b), t.responseAt y c (A.index hu hw i) = q
  change |d * scaled m j g hL - ∑ i, t.responseAt y c (A.index hu hw i)| ≤ _ at est
  rw [hq] at est
  rw [show scaled m j g hL - q / d = (d * scaled m j g hL - q) / d by
    rw [sub_div,mul_div_cancel_left₀ _ hd.ne']]
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact est.trans_eq (by unfold d m running probePrice; ring)


theorem first :
    t.responseAt y c 0 = (y 0).density := by
  rw [Linked.responseAt,t.first_bond,t.first_drift,t.first_drift]
  refine (congrArg ((y 0).density + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) ((y 0).differenceMean.zero_estimate 4)
      ((y 0).right.zero_pair 0 4)) ((y 0).left.zero_pair 1 4))).trans ?_
  simp

#print axioms first
#print axioms probe_error
end Aligned
end YMCS.Torus.ParityClover.Grid
end
