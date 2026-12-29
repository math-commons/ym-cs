import LoopMarkedPayoff
/-!
# A uniform deterministic price for the very same stationary germs
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable

open YMCS.Descent YMCS.Descent.First YMCS.Descent.Stokes
open YMCS.Torus.Vacuum.Slice.ScoreRows
open Assembly.Smoothing Assembly.Smoothing.MatrixData
open YMCS.SeriesGradient
open YMCS.Marked.XJ.Match.Compatible
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {l : ℕ+} {M N : Shape} {τ β t ξ Z μ₁ H₁ : ℝ} {k : ℤ}

open YMCS.Descent.Chart

def Clear (l : ℕ+) (τ Z μ₁ r t : ℝ) :=
  ∀ hr : 0 ≤ r,
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {F : Field (fine l M) → ℝ},
    Inputs.Stage l τ n (fine l M) β C F →
    ∀ B : Branch l M β τ F, ∀ P S, Representative B P S μ₁ (Z/l.val) →
    ∀ D, Follows B P (t/2) D → PricedAngles l M r hr (chartFee Z/l.val) D

theorem clear_small (ht : 0 < τ) (hz : 0 ≤ Z) (hm : 0 < μ₁)
    (cen : Centre.AnalyticCentres l τ) : NearZero (Clear l τ Z μ₁) := by
  obtain ⟨r₀,h₀,t₀,Z₀,ht₀,_,s⟩ := cen
  obtain ⟨a,ha,turns⟩ := turn_disk
  obtain ⟨d,δ,hd,p,sd,hδ,g,f⟩ := common_size ha t₀ Z₀ (gaugeSize l μ₁ (Z/l.val)) ht₀
  refine ⟨min 1 (min μ₁ r₀),lt_min one_pos (lt_min hm h₀),?_⟩
  intro r _ hr
  obtain ⟨u,h⟩ := le_min_iff.mp hr
  obtain ⟨hμ,v⟩ := le_min_iff.mp h
  refine ⟨min δ (δ^2/(l.val*Real.exp 3)),by positivity,?_⟩
  intro t pt b hr' n M β C F st B P S q D follow
  obtain ⟨Y,y,c⟩ := s st B
  obtain ⟨V,z⟩ := raw_series hr' h₀ v y c ht₀ hd p sd f
  obtain ⟨W,w⟩ := wide_series hr' hμ ha turns (by positivity) q z hδ g
  obtain ⟨b₁,b₂⟩ := le_min_iff.mp ((half_le_self pt.le).trans b)
  have old := Assembly.Inputs.solved st
  have read := shrink_follows w old ht q hδ (half_pos pt) b₁
  rw [unique_rows follow read]
  exact shrink_priced w hμ u q hδ (half_pos pt) b₁ b₂

#print axioms Clear
#print axioms clear_small
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
