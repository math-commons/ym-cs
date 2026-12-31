import ParityScalarCompare
/-!
# A Gaussian criterion for the leading response of the interacting continuum pair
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

/-- The continuum pair minus the centered leading term tends to zero,
    with mesh refinement at each fixed separation. -/
def leadingMatch (hL : 0 < L) (hg : 0 < g) (v l : ℕ+) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ∀ᶠ w in atTop, |oddDifference hL hg v l u w| < ε

/-- It is enough to choose one history at each grid. The window parameters
    may be selected on cofinal subsequences in the indicated order. -/
def gaussianTest (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (g : ℝ) (ht : 0 < τ) (v : ℕ+) (P : Controls) :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ b in atTop, ∃ᶠ n in atTop, ∃ᶠ k in atTop,
    ∀ᶠ u in atTop, ∀ᶠ w in atTop,
      ∃ R ∈ omittedValues S r hL g ht v P b n k u w, |R| ≤ ε

variable (a : gaussianComparison S r hL hg ht v P)
include a

theorem gaussianComparison.all_small (d : leadingMatch hL hg v l) (he : 0 < ε) :
    ∀ᶠ b in atTop, ∀ᶠ n in atTop, ∀ᶠ k in atTop, ∀ᶠ u in atTop, ∀ᶠ w in atTop,
      let V := omittedValues S r hL g ht v P b n k u w
      V.Nonempty ∧ ∀ R ∈ V, |R| ≤ ε := by
  filter_upwards [a _ (half_pos he)] with b h
  filter_upwards [h] with n i
  filter_upwards [i] with k j
  filter_upwards [j,d _ (half_pos he)] with u q t
  filter_upwards [q,t] with w x y
  refine ⟨x.1,fun R H => ?_⟩
  have f := abs_lt.mp (x.2 R H)
  exact abs_le.mpr (by have g := abs_lt.mp y; constructor <;> linarith only [f,g])

theorem gaussianComparison.match_iff :
    leadingMatch hL hg v l ↔ gaussianTest S r hL g ht v P := by
  constructor
  · intro h ε he
    refine (a.all_small h he).frequently.mono fun b c => ?_
    refine c.frequently.mono fun n d => ?_
    refine d.frequently.mono fun k e => ?_
    filter_upwards [e] with u f
    filter_upwards [f] with w i
    obtain ⟨R,m⟩ := i.1
    exact ⟨R,m,i.2 R m⟩
  intro h ε he
  obtain ⟨b,e,f⟩ := ((h _ (half_pos he)).and_eventually (a _ (half_pos he))).exists
  obtain ⟨n,d,j⟩ := (e.and_eventually f).exists
  obtain ⟨k,y,z⟩ := (d.and_eventually j).exists
  filter_upwards [y,z] with u p q
  filter_upwards [p,q] with w c m
  obtain ⟨R,r₀,hR⟩ := c
  have h₁ := abs_lt.mp (m.2 R r₀)
  have h₂ := abs_le.mp hR
  exact abs_lt.mpr (by constructor <;> linarith only [h₁,h₂])

#print axioms gaussianComparison.all_small
#print axioms gaussianComparison.match_iff
end YMCS.Torus.ParityClover.Grid
end
