import ParityShadeBound
/-!
# The remaining sign test on the aligned finite band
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


/-- Only the marked Gaussian coefficients on 2b steps enter this test. -/
def negativeBand (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (g : ℝ) (v : ℕ+) (P : Controls) (a : ℝ) (b : ℕ) :=
  ∃ᶠ u : ℕ in atTop, ∃ᶠ w : ℕ in atTop,
    ∃ (hu : b ≤ u) (hw : b ≤ w) (A : Aligned S r hL g v P u w) (c : A.h.Charts),
      (∑ i, A.coeff hu hw c i) ≤ -a

variable {S r hL}

/-- A uniform negative subsequence is equivalent to a margin on the
finite bands. This says nothing about the sign of either side. -/
theorem fullFamily.criterion (f : fullFamily S r hL g v P) (hl : 2 < l.val) (hg : 0 < g) :
    (∃ a : ℝ, 0 < a ∧ ∃ᶠ u in atTop, continuumOdd hL (separationIndex v l u) hg ≤ -a) ↔
    (∃ a : ℝ, 0 < a ∧ ∃ᶠ b in atTop, negativeBand S r hL g v P a b) := by
  constructor
  · rintro ⟨a,ha,d⟩
    refine ⟨a/2,half_pos ha,((f.limit hl hg _ (half_pos ha)).mono ?_).frequently⟩
    intro b t
    refine (d.and_eventually t).mono ?_
    rintro u ⟨q,h⟩
    refine (h.mono ?_).frequently
    rintro w ⟨hu,hw,⟨A⟩,e⟩
    obtain ⟨⟨c⟩,_,r⟩ := e A
    exact ⟨hu,hw,A,c,by linarith only [(abs_lt.mp (r c)).1,q]⟩
  rintro ⟨a,ha,d⟩
  obtain ⟨b,q,h⟩ := (d.and_eventually (f.limit hl hg _ (half_pos ha))).exists
  refine ⟨a/2,half_pos ha,(q.and_eventually h).mono ?_⟩
  rintro u ⟨t,k⟩
  obtain ⟨w,⟨hu,hw,A,c,m⟩,_,_,_,n⟩ := (t.and_eventually k).exists
  linarith only [(abs_lt.mp ((n A).2.2 c)).2,m]

theorem fullFamily.signal (f : fullFamily S r hL g v P) (hl : 2 < l.val) (hg : 0 < g)
    (ha : 0 < a) (test : ∃ᶠ b in atTop, negativeBand S r hL g v P a b) :
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, ∃ h : Geometry L t, distance L t < ε ∧ Signal hg h := by
  obtain ⟨d,pos,q⟩ := (f.criterion hl hg).mpr ⟨a,ha,test⟩
  intro ε e
  have small := (sep_limit L).comp (short_separation hl.le v)
  obtain ⟨u,t,y⟩ := (q.and_eventually (small.eventually (gt_mem_nhds e))).exists
  exact ⟨_,geom (separationIndex v l u) hL,y,signal_of_negative hg _
    (neg_of_mul_neg_right (t.trans_lt (neg_neg_of_pos pos))
      (pow_pos (geom _ hL).distance_pos 5).le)⟩

#print axioms fullFamily.criterion
#print axioms fullFamily.signal
end YMCS.Torus.ParityClover.Grid
end
