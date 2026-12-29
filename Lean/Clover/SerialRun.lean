import SerialPrefix
import LevelTubeCommon
/-!
# Physical histories with arbitrarily long fixed initial segments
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
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open Chosen Charts
variable {P : Plan l 1} {k i n d m : ℕ} {δ t J ρ s p w q : ℝ} {ht : 0 < t}
    {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {I : Laws M}
    {X : ℕ → Record}

namespace Serial
variable {α : ℝ} {g : 0 < α} {B : Book} {x : Record}

variable {j : ℕ} {β₀ : ℝ}

theorem Prefix.run {U : Bounds} (pay : Prefix P j U) (f : Choice P a h s δ p w r d m)
    (ht : 0 < t) (hd : 0 < δ) (sub : h ≤ ρ) (v : Within U t J ρ δ)
    (hk : 1 ≤ k) (floor : 0 < β₀) :
    ∀ᶠ n : ℕ in atTop, j ≤ n ∧ ∀ {M : Shape} {β : ℝ}, β₀ ≤ β → Tall m M →
      ∃ I X, Recorded P a h s δ p w r d n M β k I X ∧ Tracked P a h s δ p w r d n X ∧
        Through P a h s δ p w r d j X ht J ρ k := by
  filter_upwards [pay (a:=a) (s:=s) (p:=p) (w:=w) (r:=r) ht f.space.pos f.delay hd sub v
    hk floor] with n ok
  refine ⟨ok.1,?_⟩
  intro M β high tall
  have hb := floor.trans_le high
  obtain ⟨C,A,G,path⟩ := P.runs n M β hb
  obtain ⟨I,X,e,log⟩ := Chosen.follow f k path hb tall
  exact ⟨I,X,e,log,ok.2 high e (fun i u => log i (u.trans_le ok.1))⟩

theorem uniform_charts :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∃ P : Plan l 1, ∀ (j : ℕ) (a : ℝ), 0 < a →
      ∃ (h s δ p w r : ℝ) (d m : ℕ) (t J ρ : ℝ) (ht : 0 < t),
        Choice P a h s δ p w r d m ∧ 0 < δ ∧ h ≤ ρ ∧ 0 ≤ J ∧
        ∀ k : ℕ, 1 ≤ k → ∀ β₀ : ℝ, 0 < β₀ →
        ∀ᶠ n : ℕ in atTop, j ≤ n ∧ ∀ {M : Shape} {β : ℝ}, β₀ ≤ β → Tall m M →
          ∃ I X, Recorded P a h s δ p w r d n M β k I X ∧ Tracked P a h s δ p w r d n X ∧
            Through P a h s δ p w r d j X ht J ρ k := by
  obtain ⟨L,go⟩ := returned
  refine ⟨L,?_⟩
  intro l odd hl big
  obtain ⟨P,f⟩ := go l odd hl big
  refine ⟨P,?_⟩
  intro j a ha
  obtain ⟨U,pay⟩ := initial_segment (by omega : 2 ≤ l.val) P j
  obtain ⟨h₀,ph,run⟩ := f a ha
  obtain ⟨s,ps,g⟩ := run _ (lt_min ph U.pr) (min_le_left _ _)
  obtain ⟨d,b,pb,z⟩ := g s ps le_rfl
  obtain ⟨p,w,r,m,choice,_⟩ := z _ (lt_min pb U.pos) (min_le_left _ _)
  refine ⟨_,_,_,_,_,_,_,_,_,U.cost,U.radius,U.pt,choice,lt_min pb U.pos,min_le_right _ _,
    U.nn,fun k hk β₀ floor => ?_⟩
  exact Prefix.run pay choice U.pt (lt_min pb U.pos) (min_le_right _ _)
    ⟨le_rfl,le_rfl,le_rfl,min_le_right _ _⟩ hk floor

#print axioms Prefix.run
#print axioms uniform_charts

end Serial

end YMCS.Level.PureGuard
