import LevelPeakFrame
/-!
# From stationary expansion estimates to a common thermal trace and excitation criterion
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
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {p₀ : PhaseConstants} {W₀ : Comparison.Window l M} {I₀ : Laws (fine l M)}
variable {m d n₀ j b₀ : ℕ} {v p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

open YMCS.LatticePaths
open GaugeCover (Box)

variable {x x₀ x₁ : Site M} {i₀ : Axis} {j₀ : Axis} {f f₀ : Box} {D₁ : ℕ}

variable {w ξ : ℝ}

variable {L₀ : ℝ}

namespace Tent
open YMCS.Marked.InfiniteBox
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open YMCS.Marked.XJ.Match.Compatible


theorem peak_criterion :
    ∃ b L₀ : ℝ, 0 < b ∧ ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L₀ < l.val →
      ∃ P : Plan l 1, ∀ K c : ℝ, 0 ≤ K → 0 < c → StationaryEstimates P b K c →
      ∀ a ρ : ℝ, 0 < a → 0 < ρ →
        ∃ h₀ κ, 0 < h₀ ∧ 0 < κ ∧ ∀ h, 0 < h → h ≤ h₀ →
          ∃ limit, 0 < limit ∧ ∀ u₀, 0 < u₀ → u₀ ≤ limit →
            ∃ e, 0 < e ∧ ∀ s, 0 < s → s ≤ e →
              ∃ (d : ℕ) (upper : ℝ), 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
                ∃ p w r m, Buffered P a h s δ p w r u₀ d m ∧
                ∀ t J K₁ A : ℝ, ∀ ht : 0 < t, 0 ≤ J → 0 < K₁ → 0 ≤ A →
                ∃ p₀ : PhaseConstants, p₀.κ = κ ∧ p₀.K = K₁ ∧ p₀.A = A ∧
                ∃ σ₀ θ₀ : ℝ, 0 < σ₀ ∧ 0 < θ₀ ∧
                ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ θ, 0 < θ → θ ≤ θ₀ →
                ∀ D, 0 < D → 8*θ ≤ D*t → ∀ E, 0 < E →
                  ∃ᶠ k : ℕ in atTop, ∃ g : Grid D θ k l.val,
                    Delayed P a h s δ p w r σ d g.scheme k ∧ StopControl l k s r g.scheme ∧
                    Joined g s h σ d ∧ ∃ V : ℝ, 0 < V ∧ Canonical.Family l 1 (k:ℤ) V ∧
                    ∃ trial : Trial l k, Shared trial V ∧
                      ((∃ᶠ n in atTop, TraceTest g P a h s δ p w r d ht J ρ p₀ E n) →
                       Constructed k ∧ (trial.sees → GapAt k (2*k))) := by
  obtain ⟨b,hb,frames⟩ := frame_estimate
  obtain ⟨L₀,main⟩ := trace_tests
  refine ⟨b,L₀,hb,?_⟩
  intro l odd big high
  obtain ⟨P,use⟩ := main l odd big high
  refine ⟨P,?_⟩
  intro K c hk hc law a ρ ha hy
  obtain ⟨L,_,go⟩ := use b K c hb hk hc frames law
  obtain ⟨h₀,η,κ,ξ,hp,_,hp₀,choice⟩ := go a ρ ha hy
  refine ⟨h₀,κ,hp,hp₀,?_⟩
  intro h hh sm
  obtain ⟨rates,limit,pos,cuts⟩ := choice h hh sm
  refine ⟨limit,pos,?_⟩
  intro u₀ hu low
  obtain ⟨e,pe,tune⟩ := cuts u₀ hu low
  refine ⟨e,pe,?_⟩
  intro s hs cost
  obtain ⟨d,upper,pd,scheme⟩ := tune s hs cost
  refine ⟨d,upper,pd,?_⟩
  intro δ hδ small
  obtain ⟨p,w,r,m,buffer,moves,room⟩ := scheme δ hδ small
  refine ⟨p,w,r,m,buffer,?_⟩
  intro t J K₁ A ht nn pk na
  obtain ⟨z,bill,choices⟩ := room t J ht nn
  obtain ⟨p₀,f,p₁,p₂,p₃⟩ := rates t J K₁ A nn pk na
  exact ⟨p₀,p₁,p₂,p₃,trace_levels moves buffer bill choices f hs hh ht⟩

#print axioms peak_criterion
end Tent

end YMCS.Level.PureGuard
