import LevelVaryRecord
/-!
# One-competitor tests on arbitrarily large common even levels
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
variable {L : Finset (Site M × Axis)}
variable {u v : Space M} {δ q : ℝ} {F : Field M → ℝ} {G : Dens M}
  {P : Plan l 1} {n m : ℕ}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
open YMCS.Contour
variable {J t ρ z s p w b : ℝ} {k : ℕ} {I : Laws M} {D : Field M → ℝ}
variable {S : Set (Field M)} {ht : 0 < t} {b' : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
variable {i d b₀ j : ℕ} {u₀ σ θ D₀ : ℝ} {X : ℕ → Record}
  {R : Shape3} {γ : Grid D₀ θ k l.val}

theorem sparse_levels :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∃ P : Plan l 1, ∀ a ρ : ℝ, 0 < a → 0 < ρ →
        ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
          h ≤ ρ/2 ∧ ∃ limit, 0 < limit ∧ ∀ u₀, 0 < u₀ → u₀ ≤ limit →
            ∃ e, 0 < e ∧ ∀ s, 0 < s → s ≤ e →
              ∃ (d : ℕ) (upper : ℝ), 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
                ∃ p w r m, Buffered P a h s δ p w r u₀ d m ∧
                  ∀ (b₀ : ℕ) (q t J : ℝ), 0 < q → 0 < t → 0 ≤ J →
                    ∃ z, Bill P h b₀ z q ∧
                      InnerLevels P a h s δ p w r u₀ d m b₀ z q (changeCost b₀ t J) := by
  obtain ⟨L,f⟩ := interior_tests
  refine ⟨L,?_⟩
  intro l o hl big
  obtain ⟨P,y₀⟩ := f l o hl big
  refine ⟨P,?_⟩
  intro a ρ ha hy
  obtain ⟨h₀,pos,x⟩ := y₀ a ha
  refine ⟨_,lt_min pos (lt_min (half_pos hy) (half_pos P.core.width)),?_⟩
  intro h ph bound
  obtain ⟨below,b,c⟩ := (le_min_iff.trans (and_congr_right fun _ => le_min_iff)).mp bound
  obtain ⟨limit,e,z⟩ := x h ph below
  refine ⟨b,limit,e,?_⟩
  intro u₀ hu small
  obtain ⟨a₀,t₀,v₀⟩ := z u₀ hu small
  refine ⟨a₀,t₀,?_⟩
  intro s hs near
  obtain ⟨d,upper,g₀,j₀⟩ := v₀ s hs near
  refine ⟨d,upper,g₀,?_⟩
  intro δ positive thin
  obtain ⟨p,w,r,m,k₀,rates⟩ := j₀ δ positive thin
  refine ⟨p,w,r,m,k₀,?_⟩
  intro b₀ q t J hq hp hj
  obtain ⟨z₀,bill⟩ := k₀.choice.space.bill c b₀ hq
  exact ⟨z₀,bill,rates b₀ _ q _ bill.pos bill.unit hq (changeCost_nn b₀ hp hj)⟩

#print axioms sparse_levels

end YMCS.Level.PureGuard
