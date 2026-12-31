import ParityMomentWindow
/-!
# Perturbative comparison from four unconditioned field differences in a fixed window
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


def matchesByFields (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (hg : 0 < g) (ht : 0 < τ) (v : ℕ+) (P : Controls) (b n : ℕ) (ε δ : ℝ) :=
  ∀ᶠ u in atTop, ∀ᶠ w in atTop,
    (traceValues S r hL g ht v P b n u w).Nonempty ∧
    ∀ (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings),
      t.SharedReadings q → A.fieldWindow t ht q δ b n →
      let m := separationIndex v l u
      let j := meshIndex l w
      let R := A.gaussianRemainder t ht q b n
      |interactingError m j g hL + R| < ε ∧
        |continuumOdd hL m hg - wilson m j g + R| < ε

theorem matchesByMoments.from_fields {δ : ℝ}
    (a : matchesByMoments S r hL hg ht v P b n ε δ) :
    matchesByFields S r hL hg ht v P b n ε δ := by
  filter_upwards [a] with u w
  filter_upwards [w] with j d
  exact ⟨d.1,fun A t q s e => d.2 A t q s (A.fields_window t ht q s e)⟩

theorem field_estimate (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), Odd l.val ∧ 32 ≤ l.val ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop,
      ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L, ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls,
        fullFamily S r hL g v P ∧
        ∀ᶠ n in atTop, ∃ δ : ℝ, 0 < δ ∧ matchesByFields S r hL hg ht v P b n ε δ := by
  obtain ⟨l,S,r,e,k,b⟩ := moment_estimate ht hg
  refine ⟨l,S,r,e,k,fun ε h => ?_⟩
  filter_upwards [b ε h] with b z
  filter_upwards [z] with L c hL
  filter_upwards [c hL] with v a
  obtain ⟨P,y,x⟩ := a
  refine ⟨P,y,?_⟩
  filter_upwards [x] with n p
  obtain ⟨δ,f,j⟩ := p
  exact ⟨δ,f,j.from_fields⟩

#print axioms matchesByMoments.from_fields
#print axioms field_estimate
end YMCS.Torus.ParityClover.Grid
end
