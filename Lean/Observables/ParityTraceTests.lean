import ParityTraceSmall
/-!
# Sufficient tests for strict sign and for two-sided perturbative comparison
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


def orderChecks (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    (g : ℝ) (ht : 0 < τ) (v : ℕ+) (P : Controls) (b n : ℕ) (allow : ℝ → Prop) :=
  ∀ δ : ℝ, 0 < δ → ∃ᶠ u in atTop, ∃ᶠ w in atTop,
    ∃ (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings),
      t.SharedReadings q ∧ A.orderWindow t ht q δ b n ∧ allow (A.gaussianRemainder t ht q b n)

theorem traceAccurate.perturbative (hl : 3 ≤ l.val) (o : Odd l.val) (he : 0 < ε)
    (a : traceAccurate S r hL hg ht v P b n (ε/3))
    (test : orderChecks S r hL g ht v P b n (fun y => |y| ≤ ε/3)) :
    ∃ᶠ u in atTop, ∃ᶠ w in atTop,
      |targetError hL (separationIndex v l u) hg (meshIndex l w)| < ε := by
  obtain ⟨δ,c,e⟩ := order_tolerance hl o (by positivity : 0 < ε/3) S r hL hg ht v P b n
  refine ((test δ c).and_eventually (a.and e)).mono ?_
  rintro u ⟨f,p,k⟩
  refine (f.and_eventually (p.and k)).mono ?_
  rintro w ⟨⟨A,t,q,h,x,y⟩,⟨_,j⟩,v₀⟩
  have b₀ := abs_lt.mp (j _ ⟨A,t,q,h,rfl⟩)
  have d := abs_lt.mp (v₀ A t q x)
  have h₀ := abs_le.mp y
  apply abs_lt.mpr
  constructor <;> linarith only [b₀.1,b₀.2,d.1,d.2,h₀.1,h₀.2]

theorem traceAccurate.strict (hl : 3 ≤ l.val) (o : Odd l.val)
    (a : traceAccurate S r hL hg ht v P b n (reserve g))
    (test : orderChecks S r hL g ht v P b n (fun y => -(reserve g/2) ≤ y)) :
    ∃ᶠ u in atTop, Signal hg (geom (separationIndex v l u) hL) := by
  obtain ⟨δ,c,e⟩ := order_tolerance hl o (half_pos (reserve_pos hg)) S r hL hg ht v P b n
  refine a.signal (((test δ c).and_eventually e).mono ?_)
  rintro u ⟨f,h⟩
  refine (f.and_eventually h).mono ?_
  rintro w ⟨⟨A,t,q,r₀,x,y⟩,k⟩
  refine ⟨_,⟨A,t,q,r₀,rfl⟩,?_⟩
  linarith only [(abs_lt.mp (k A t q x)).2,y]

#print axioms traceAccurate.perturbative
#print axioms traceAccurate.strict
end YMCS.Torus.ParityClover.Grid
end
