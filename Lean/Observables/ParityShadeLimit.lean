import ParityShadeRun
/-!
# Uniform quantifiers for the finite set of remaining conditional integrals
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


def continuumOdd (m : ℕ+) (hg : 0 < g) :=
  distance L (fraction m)^5 * (mixed hg (geom m hL) 1).im

lemma high_zero (P : Controls) (g L : ℝ) :
    Tendsto (fun m => highPrice P g (distance L (fraction m))) atTop (𝓝 0) := by
  have t := sep_limit L
  simpa only [highPrice,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
    (t.const_mul (P.high*(g/4)^2)).add ((t.pow 2).const_mul (P.rough*(g/4)^3))

lemma outside_zero (hl : 2 ≤ l.val) (g : ℝ) :
    Tendsto (fun b => outsideCost r*radius l b*(g/4)) atTop (𝓝 0) := by
  simpa using ((radius_zero hl).const_mul (outsideCost r)).mul_const (g/4)

variable {S r hL}

def approximates (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L) (hg : 0 < g)
    (v : ℕ+) (P : Controls) (ε : ℝ) (b : ℕ) :=
  ∀ᶠ u : ℕ in atTop, ∀ᶠ w : ℕ in atTop, ∃ (hu : b ≤ u) (hw : b ≤ w),
    Nonempty (Aligned S r hL g v P u w) ∧
    ∀ A : Aligned S r hL g v P u w, Nonempty A.h.Charts ∧
      (∀ i, A.h.x (A.index hu hw i) = position l i) ∧
      ∀ c : A.h.Charts,
        |continuumOdd hL (separationIndex v l u) hg - ∑ i, A.coeff hu hw c i| < ε

theorem fullFamily.limit (f : fullFamily S r hL g v P) (hl : 2 < l.val)
    (hg : 0 < g) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ b in atTop, approximates S r hL hg v P ε b := by
  have e : 0 < ε/3 := by positivity
  filter_upwards [(outside_zero S r hl.le g).eventually (gt_mem_nhds e)] with b tail
  have q := (high_zero P g L).comp (short_separation hl.le v)
  unfold approximates
  filter_upwards [q.eventually (gt_mem_nhds e),eventually_ge_atTop b] with u high hu
  have a := (scaled_limit (separationIndex v l u) hg hL).comp (fine_mesh hl.le)
  filter_upwards [(Metric.tendsto_nhds.mp a) _ e,eventually_ge_atTop b,
    eventually_gt_atTop (0:ℕ)] with w grid hw pos
  refine ⟨hu,hw,f.aligned (by omega),fun A => ⟨A.h.available,A.relative hu hw hg,fun c => ?_⟩⟩
  rw [Real.dist_eq,abs_sub_comm] at grid
  have k := A.error hu hw hl hg c
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add grid
    (k.trans_lt (add_lt_add high tail))).trans_eq (by ring))

#print axioms fullFamily.limit
end YMCS.Torus.ParityClover.Grid
end
