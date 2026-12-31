import ParityReleaseLimit
/-!
# Both unrestricted comparisons in the required order of limits

One can test either the complete sum or the fixed band. Both
estimate the same discrepancy from the centered model. No assumption
on the transported entries is made in the error estimate.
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

open Aligned
variable {ht : 0 < τ} {hg : 0 < g} {ε : ℝ}

def releaseAccurate (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L) (hg : 0 < g)
    (ht : 0 < τ) (v : ℕ+) (P : Controls) (b : ℕ) (ε : ℝ) :=
  ∀ᶠ u in atTop, ∀ᶠ w in atTop,
    (releaseValues S r hL g ht v P b u w).Nonempty ∧
    ∀ x ∈ releaseValues S r hL g ht v P b u w,
      |targetError hL (separationIndex v l u) hg (meshIndex l w) - x.1| < ε ∧
      |targetError hL (separationIndex v l u) hg (meshIndex l w) - x.2| < ε

theorem release_odd_history (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), Odd l.val ∧ 32 ≤ l.val ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop,
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧ releaseAccurate S r hL hg ht v P b ε := by
  obtain ⟨l,S,r,o,hl,d⟩ := full_odd_histories ht hg
  refine ⟨l,S,r,o,hl,fun ε he => ?_⟩
  have t := ((radius_zero (l:=l) (by omega)).const_mul (Linked.outsideCost r)).mul_const (g/4)
  rw [mul_zero,zero_mul] at t
  filter_upwards [t.eventually (ge_mem_nhds (half_pos he))] with b tail
  filter_upwards [d] with L a hL
  filter_upwards [a hL,(stop_limit hg hL).eventually
    (eventually_ge_atTop (Release.threshold S.setup (3*(L*g/4)^3)))] with v f large
  obtain ⟨P,f⟩ := f
  refine ⟨P,f,?_⟩
  unfold releaseAccurate
  filter_upwards [f.release_accuracy (by omega) ht hg large b (half_pos he)] with u cu
  filter_upwards [cu] with w hw
  refine ⟨hw.1,fun x hx => ?_⟩
  have h := hw.2 x hx
  exact ⟨h.1.trans (half_lt_self he),
    h.2.trans_le ((add_le_add_right tail _).trans_eq (add_halves ε))⟩

theorem release_history (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), 32 ≤ l.val ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop,
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧ releaseAccurate S r hL hg ht v P b ε := by
  obtain ⟨l,S,r,_,h⟩ := release_odd_history ht hg
  exact ⟨l,S,r,h⟩

theorem releaseAccurate.signal
    (a : releaseAccurate S r hL hg ht v P b (reserve g))
    (test : ∃ᶠ u in atTop, ∃ᶠ w in atTop,
      ∃ x ∈ releaseValues S r hL g ht v P b u w, min x.1 x.2 ≤ reserve g) :
    ∃ᶠ u in atTop, Signal hg (geom (separationIndex v l u) hL) := by
  refine (test.and_eventually a).mono ?_
  rintro u ⟨c,t⟩
  obtain ⟨w,⟨x,hx,small⟩,_,f⟩ := (c.and_eventually t).exists
  obtain ⟨m,n⟩ := f x hx
  have z : continuumOdd hL (separationIndex v l u) hg < 0 := by
    unfold targetError at m n
    have k := model_bound (separationIndex v l u) hg (meshIndex l w)
    rcases min_le_iff.mp small with r|r
    · linarith only [k,r,(abs_lt.mp m).2]
    linarith only [k,r,(abs_lt.mp n).2]
  exact signal_of_negative hg _ (neg_of_mul_neg_right z (pow_pos (geom _ hL).distance_pos 5).le)

#print axioms release_odd_history
#print axioms release_history
#print axioms releaseAccurate.signal
end YMCS.Torus.ParityClover.Grid
end
