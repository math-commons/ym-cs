import ParityScalarCriterion
/-!
# A one-sided Gaussian test for separation from pure Yang–Mills at every coupling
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
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}

open Aligned Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
variable {ht : 0 < τ} {hg : 0 < g} {ε : ℝ}
variable {n : ℕ}

/-- A negative margin in units of the scaled observable, at a physical separation. -/
def detected (hL : 0 < L) (hg : 0 < g) (v l : ℕ+) (u : ℕ) (η : ℝ) :=
  continuumOdd hL (separationIndex v l u) hg ≤ -η ∧
    Signal hg (geom (separationIndex v l u) hL)

lemma detect {η : ℝ} (d : 0 < η)
    (h : continuumOdd hL (separationIndex v l u) hg ≤ -η) :
    detected hL hg v l u η := by
  exact ⟨h,signal_of_negative hg _ (neg_of_mul_neg_right
    (h.trans_lt (neg_neg_of_pos d)) (pow_pos (geom _ hL).distance_pos 5).le)⟩

theorem leadingMatch.signal (d : leadingMatch hL hg v l) :
    ∀ᶠ u in atTop, detected hL hg v l u (reserve g) := by
  filter_upwards [d _ (reserve_pos hg)] with u e
  obtain ⟨w,h⟩ := e.exists
  apply detect (reserve_pos hg)
  have a := (abs_lt.mp h).2
  unfold oddDifference at a
  dsimp only at a
  linarith only [model_bound (separationIndex v l u) hg (meshIndex l w),a]

/-- An arbitrarily sparse sequence suffices for detection. No two-sided bound
    or smallness relative to the absolute size of the model is required. -/
def retainsMargin (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (g : ℝ) (ht : 0 < τ) (v : ℕ+) (P : Controls) (η : ℝ) :=
  ∃ᶠ b in atTop, ∃ᶠ n in atTop, ∃ᶠ k in atTop, ∃ᶠ u in atTop, ∃ᶠ w in atTop,
    ∃ R ∈ omittedValues S r hL g ht v P b n k u w,
      model (separationIndex v l u) g (meshIndex l w) + η ≤ R

variable (a : gaussianComparison S r hL hg ht v P)
include a

theorem gaussianComparison.signal {η : ℝ} (d : 0 < η)
    (h : retainsMargin S r hL g ht v P η) :
    ∃ᶠ u in atTop, detected hL hg v l u (η/2) := by
  obtain ⟨b,e,f⟩ := (h.and_eventually (a _ (half_pos d))).exists
  obtain ⟨n,y,z⟩ := (e.and_eventually f).exists
  obtain ⟨k,s,t⟩ := (y.and_eventually z).exists
  refine (s.and_eventually t).mono ?_
  rintro u ⟨c,i⟩
  obtain ⟨w,⟨R,hR,x⟩,q⟩ := (c.and_eventually i).exists
  apply detect (half_pos d)
  have r₀ := (abs_lt.mp (q.2 R hR)).2
  unfold oddDifference at r₀
  dsimp only at r₀
  linarith only [x,r₀]

theorem gaussianComparison.cancellation :
    ∀ᶠ b in atTop, ∀ᶠ n in atTop, ∀ᶠ k in atTop, ∀ᶠ u in atTop, ∀ᶠ w in atTop,
      ¬ Signal hg (geom (separationIndex v l u) hL) →
      ∀ R ∈ omittedValues S r hL g ht v P b n k u w, R < -reserve g := by
  filter_upwards [a _ (reserve_pos hg)] with b h
  filter_upwards [h] with n d
  filter_upwards [d] with k e
  filter_upwards [e] with u i
  filter_upwards [i] with w j
  intro f R hR
  have x := (abs_lt.mp (j.2 R hR)).2
  unfold oddDifference at x
  dsimp only at x
  have s : 0 ≤ continuumOdd hL (separationIndex v l u) hg := by
    by_contra! z
    exact f (signal_of_negative hg _ (neg_of_mul_neg_right z (pow_pos (geom _ hL).distance_pos 5).le))
  linarith only [x,s,model_bound (separationIndex v l u) hg (meshIndex l w)]

#print axioms leadingMatch.signal
#print axioms gaussianComparison.signal
#print axioms gaussianComparison.cancellation
end YMCS.Torus.ParityClover.Grid
end
