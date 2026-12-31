import ParityEarlyLimit
/-!
# The connected mixed pair is the last signed field in the matching test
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

theorem residual_history (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), Odd l.val ∧ 32 ≤ l.val ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop,
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧
        ∀ᶠ n in atTop, residualAccurate S r hL hg ht v P b n ε := by
  obtain ⟨l,S,r,o,hl,f⟩ := mixed_history ht hg
  refine ⟨l,S,r,o,hl,fun ε he => ?_⟩
  filter_upwards [f _ (half_pos he)] with b h
  filter_upwards [h] with L a hL
  filter_upwards [a hL,(stop_limit hg hL).eventually
    (eventually_ge_atTop (2 * radialCost S.setup))] with v u wide
  obtain ⟨P,t,c⟩ := u
  exact ⟨P,t,reduce_singles (by omega) o he wide c⟩

theorem residualAccurate.signal {n : ℕ}
    (a : residualAccurate S r hL hg ht v P b n (reserve g))
    (test : ∃ᶠ u in atTop, ∃ᶠ w in atTop,
      ∃ x ∈ residualValues S r hL g ht v P b n u w, x ≤ reserve g) :
    ∃ᶠ u in atTop, Signal hg (geom (separationIndex v l u) hL) := by
  refine (test.and_eventually a).mono ?_
  rintro u ⟨c,t⟩
  obtain ⟨w,⟨x,hx,small⟩,_,f⟩ := (c.and_eventually t).exists
  have z : continuumOdd hL (separationIndex v l u) hg < 0 := by
    have h := (abs_lt.mp (f x hx)).2
    unfold targetError at h
    linarith only [model_bound (separationIndex v l u) hg (meshIndex l w),small,h]
  exact signal_of_negative hg _ (neg_of_mul_neg_right z (pow_pos (geom _ hL).distance_pos 5).le)

#print axioms residual_history
#print axioms residualAccurate.signal
end YMCS.Torus.ParityClover.Grid
end
