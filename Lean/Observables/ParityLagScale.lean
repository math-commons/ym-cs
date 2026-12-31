import JetLagWindow
import ParityProfileReduction
/-!
# Independent geometric errors for the outside scales and older incoming deviations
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

def lagPrice (r : Rule S.setup) (P : Controls) (g d : ℝ) :=
  4*splitCost r*(g/4)^2*d + (P.rough + 1 + 4*probeCost r)*(g/4)^3*d^2

lemma lag_zero (g L : ℝ) :
    Tendsto (fun m => lagPrice S r P g (distance L (fraction m))) atTop (𝓝 0) := by
  have t := sep_limit L
  simpa only [lagPrice,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
    (t.const_mul (4*splitCost r*(g/4)^2)).add ((t.pow 2).const_mul ((P.rough + 1 + 4*probeCost r)*(g/4)^3))

variable {S r hL}
namespace Aligned
variable (A : Aligned S r hL g v P u w)

variable (hu : b ≤ u) (hw : b ≤ w) (t : A.Path) (y : t.Readings) (c : t.Expansions) {n : ℕ} (V : t.Views n)

def lagCoeff (i : Fin (2*b)) :=
  t.limitedAt y c V (A.index hu hw i) / distance L (fraction (separationIndex v l u))

theorem lag_error (far : b+n ≤ w) (hl : 2 < l.val) (hg : 0 < g) (small : L*g/4 ≤ 1) :
    |scaled (separationIndex v l u) (meshIndex l w) g hL - ∑ i, A.lagCoeff hu hw t y c V i| ≤
      lagPrice S r P g (distance L (fraction (separationIndex v l u))) +
        (outsideCost r*radius l b + allCost r*radius l n)*(g/4) := by
  let m := separationIndex v l u
  let j := meshIndex l w
  let d := distance L (fraction m)
  have hd : 0 < d := (geom m hL).distance_pos
  have start : ∀ i ∈ A.h.window (radius l b), n ≤ i.val := by
    intro i e
    have a := ((A.member hl hg b i).mp e).1
    omega
  have est := t.limited_window y c V (radius_pos l b).le (run_small m hL hg small) start
  rw [initial_value _ _ hL hg,window_eq S r hL hl hg A.h A.length A.endpt A.exactPath,
    middle_sum A.length hu hw] at est
  unfold lagCoeff
  rw [← Finset.sum_div]
  generalize hq : ∑ i : Fin (2*b), t.limitedAt y c V (A.index hu hw i) = q
  change |d * scaled m j g hL - ∑ i, t.limitedAt y c V (A.index hu hw i)| ≤ _ at est
  rw [hq] at est
  rw [show scaled m j g hL - q / d = (d * scaled m j g hL - q) / d by
    rw [sub_div,mul_div_cancel_left₀ _ hd.ne']]
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact est.trans_eq (by unfold d m running lagPrice Carry.factor radius; ring)



#print axioms lag_error
end Aligned
end YMCS.Torus.ParityClover.Grid
end
