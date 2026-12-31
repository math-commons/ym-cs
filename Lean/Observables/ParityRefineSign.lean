import ParityRefineLimit
/-!
# A sufficient strict sign test on the propagated coefficients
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

def propagatedTest (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (g : ℝ) (v : ℕ+) (P : Controls) (ε : ℝ) (b : ℕ) :=
  ∃ᶠ u : ℕ in atTop, ∃ᶠ w : ℕ in atTop,
    ∃ (hu : b ≤ u) (hw : b ≤ w) (A : Aligned S r hL g v P u w)
      (t : A.Path) (y : t.Readings) (c : t.Expansions), (∑ i, A.probeCoeff hu hw t y c i) ≤ -ε

variable {S r hL} {ε : ℝ}

theorem probeAccurate.margin {hg : 0 < g} (e : probeAccurate S r hL hg v P ε b)
    (test : propagatedTest S r hL g v P (2*ε) b) :
    ∃ᶠ u in atTop, continuumOdd hL (separationIndex v l u) hg < -ε := by
  refine (test.and_eventually e).mono ?_
  rintro u ⟨q,h⟩
  obtain ⟨w,⟨hu,hw,A,t,y,c,m⟩,_,_,_,n⟩ := (q.and_eventually h).exists
  linarith only [(abs_lt.mp (((n A).2 t).2.2 y c)).2,m]

theorem fullFamily.propagated_signal (f : fullFamily S r hL g v P) (hl : 2 < l.val)
    (hg : 0 < g) (he : 0 < ε) (small : L*g/4 ≤ 1)
    (quiet : outsideCost r*radius l b*(g/4) ≤ ε/3)
    (test : propagatedTest S r hL g v P (2*ε) b) :
    ∀ d : ℝ, 0 < d → ∃ t : ℝ, ∃ h : Geometry L t, distance L t < d ∧
      distance L t^5 * (mixed hg h 1).im < -ε ∧ Signal hg h := by
  have q := (f.probe_accuracy hl hg ε he small quiet).margin test
  intro d hd
  have small := (sep_limit L).comp (short_separation hl.le v)
  obtain ⟨u,n,y⟩ := (q.and_eventually (small.eventually (gt_mem_nhds hd))).exists
  exact ⟨_,geom (separationIndex v l u) hL,y,n,signal_of_negative hg _
    (neg_of_mul_neg_right (n.trans (neg_neg_of_pos he)) (pow_pos (geom _ hL).distance_pos 5).le)⟩

#print axioms probeAccurate.margin
#print axioms fullFamily.propagated_signal
end YMCS.Torus.ParityClover.Grid
end
