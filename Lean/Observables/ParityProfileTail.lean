import ParityProfileChannel
/-!
# Uniform bounds for the three families in each shell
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

variable (q : t.Readings) (c : t.Expansions)

theorem shell_price (hl : 2 < l.val) (hg : 0 < g) (small : L*g/4 ≤ 1) (b : ℕ) (j : Fin 3) :
    |A.shell t q c b j| ≤
      3*(outsideCost r*radius l b*(g/4)) +
        probePrice S r P g (distance L (fraction (separationIndex v l u))) := by
  let d := distance L (fraction (separationIndex v l u))
  have hd : 0 < d := (geom _ hL).distance_pos
  have h := t.tail_components q c (A.real_start t) (A.empty t)
    (run_small _ hL hg small) (radius_pos l b).le
  let B := A.block (b+1) \ A.block b
  have a : B ⊆ (A.block b)ᶜ := fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2
  have p (i : Fin (A.h.n+1)) : 0 ≤ t.variationAt q c i :=
    (abs_nonneg _).trans (A.channel_le t q c i j)
  have e : |∑ i ∈ B, A.channel t q c i j| ≤ ∑ i ∈ (A.block b)ᶜ, t.variationAt q c i :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => A.channel_le t q c i j).trans
      (sum_le_sum_of_subset_of_nonneg a (fun i _ _ => p i)))
  rw [shell,bandSum,bandSum,← sub_div,← sum_sdiff (A.nested hl hg b),add_sub_cancel_right,
    abs_div,abs_of_pos hd,div_le_iff₀ hd]
  refine (e.trans h).trans ?_
  have u := mul_nonneg P.rough_nn (pow_nonneg (run_pos (separationIndex v l u) hL hg).le 3)
  unfold running probePrice
  unfold running at u
  linarith only [u]

theorem band_read (b : ℕ) :
    ∑ j, A.bandSum t q c b j = (∑ i ∈ A.block b, t.responseAt q c i) /
      distance L (fraction (separationIndex v l u)) := by
  unfold bandSum
  rw [← sum_div,sum_comm]
  simp_rw [A.channel_sum t q c]

theorem compare (hg : 0 < g) (small : L*g/4 ≤ 1) (b : ℕ) :
    |scaled (separationIndex v l u) (meshIndex l w) g hL - ∑ j, A.bandSum t q c b j| ≤
      probePrice S r P g (distance L (fraction (separationIndex v l u))) +
        outsideCost r*radius l b*(g/4) := by
  let m := separationIndex v l u
  let j := meshIndex l w
  let d := distance L (fraction m)
  have hd : 0 < d := (geom m hL).distance_pos
  have h := t.window_error q c (A.empty t) (run_small m hL hg small) (radius_pos l b).le
  simp_rw [t.response_eq q c (A.real_start t)] at h
  rw [initial_value _ _ hL hg] at h
  rw [A.band_read t q c b,← mul_div_cancel_left₀ (scaled m j g hL) hd.ne',← sub_div,
    abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact h.trans_eq (by unfold running probePrice; ring)

#print axioms shell_price
#print axioms compare
end Aligned
end YMCS.Torus.ParityClover.Grid
end
