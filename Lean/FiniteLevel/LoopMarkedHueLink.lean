import LoopMarkedHueCurl
/-!
# A common scalar response with the same link and face decomposition price
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped Classical ContDiff
noncomputable section
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Hue
open YMCS.Descent YMCS.Descent.First YMCS.Descent.Stokes
open YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Combined Combined.Axial
open Schur.Estimate LatticePaths Prediction Germ Stationary
open ScoreRows ScoreRows.Propagation
open Assembly.Smoothing Assembly.Smoothing.MatrixData
open YMCS.AnalyticHistory YMCS.AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.SpatialCost
open YMCS.Marked.XJ.Match.Compatible YMCS.Marked.XJ.Match.Compatible.LocalLift
variable {l : ℕ+} {M : Shape} {β τ r c : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    {P : Potential l M} {S : EdgeRows l M} (rep : Representative B P S r c)
    {k : ℤ} {p : Setup l τ k} {H : ℝ}

theorem copy_link (v : LinkForm p (transposeRows S) H) :
    LinkForm p (transposeRows (edgeCopy S)) H := by
  intro x i j
  obtain ⟨d,w,a,b,h⟩ := v x i 0
  refine ⟨singleChannel j d,faceCopy j w,(link_price j d).trans a,
    (add_le_add (link_rent _ _ _) (face_rent _ _ _)).trans b,?_⟩
  rintro ⟨e,k⟩
  rw [face_sum]
  by_cases g : k = j
  · subst k
    simpa only [transposeRows,edgeCopy,singleChannel,if_pos] using h (e,0)
  simp [transposeRows,edgeCopy,singleChannel,g]

open Stable Comparison

include old ht in
theorem chosen_copy {A' : Field (fine l M) → ℝ} {E : Branch l M β τ A'}
    {m H₀ t b ε δ ξ Z : ℝ} {s : Scale l m H₀} {J : Laws (fine l M)}
    (v : PairedHere s t b ε δ ξ Z r H B E J) :
    ∃ P S, Representative B (gaugeCopy P) (edgeCopy S) r (Z/l.val) ∧
      (∀ {k : ℤ} (p : Setup l τ k), p.s₂.r ≤ r → LinkForm p (transposeRows (edgeCopy S)) H) ∧
      ∃ D : AnglesAt l M, Chart.Follows B (gaugeCopy P) (t/2) D ∧
        derived D = transposeRows (edgeCopy S) ∧
        CertifiedPair s E t b ε δ ξ J.a D (gaugeCopy P) := by
  obtain ⟨⟨P,S,q,f⟩,any⟩ := v
  have a := channel_rep B old ht q
  exact ⟨P,S,a,fun p h => copy_link (f p h),any _ _ a⟩

#print axioms copy_link
#print axioms chosen_copy
end YMCS.Torus.WilsonLoop.Marked.Ball.Hue
