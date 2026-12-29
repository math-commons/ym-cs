import LevelPeakTrial
/-!
# The geometry, small-link radius, collar and patch choices in order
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

theorem trace_tests :
    ∃ L₀ : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L₀ < l.val →
      ∃ P : Plan l 1, ∀ b K c : ℝ, 0 < b → 0 ≤ K → 0 < c →
        FrameEstimate b → StationaryEstimates P b K c →
      ∃ L : ℝ, 1 ≤ L ∧ ∀ a ρ : ℝ, 0 < a → 0 < ρ →
        ∃ h₀ η κ ξ, 0 < h₀ ∧ 0 < η ∧ 0 < κ ∧ ∀ h, 0 < h → h ≤ h₀ →
          (∀ t J K A : ℝ, 0 ≤ J → 0 < K → 0 ≤ A →
            ∃ p₀ : PhaseConstants, Rates P h ρ J t η ξ p₀ ∧ p₀.κ = κ ∧ p₀.K = K ∧ p₀.A = A) ∧
          ∃ limit, 0 < limit ∧ ∀ u₀, 0 < u₀ → u₀ ≤ limit →
            ∃ e, 0 < e ∧ ∀ s, 0 < s → s ≤ e →
              ∃ (d : ℕ) (upper : ℝ), 0 < upper ∧ ∀ δ, 0 < δ → δ ≤ upper →
                ∃ p w r m, Buffered P a h s δ p w r u₀ d m ∧ MovesAt P L h u₀ r ∧
                  ∀ t J : ℝ, 0 < t → 0 ≤ J →
                    ∃ z, Bill P h (patchCount r L) z (patchPrize r) ∧
                      InnerLevels P a h s δ p w r u₀ d m (patchCount r L) z (patchPrize r)
                        (changeCost (patchCount r L) t J) := by
  obtain ⟨L₁,x⟩ := tests
  obtain ⟨L₂,y⟩ := gentle (τ:=1) zero_lt_one
  refine ⟨max L₁ L₂,?_⟩
  intro l odd big high
  obtain ⟨e₁,e₂⟩ := max_lt_iff.mp high
  obtain ⟨P,main⟩ := x l odd big e₁
  refine ⟨P,?_⟩
  intro b K c hb hk hc frames law
  obtain ⟨L,hL,work⟩ := law.moves frames hb hk hc (by omega) (y l odd (by omega) e₂)
  refine ⟨L,hL,?_⟩
  intro a ρ ha hy
  obtain ⟨h₀,η,κ,ξ,hp,he,hk₀,choose⟩ := main a ρ ha hy
  refine ⟨h₀,η,κ,ξ,hp,he,hk₀,?_⟩
  intro h hh sm
  obtain ⟨use,δ₁,d₁,setup⟩ := choose h hh sm
  obtain ⟨δ₂,d₂,moves⟩ := work h hh
  refine ⟨use,min δ₁ δ₂,lt_min d₁ d₂,?_⟩
  intro u₀ hu low
  obtain ⟨e,pe,next⟩ := setup u₀ hu (low.trans (min_le_left _ _))
  refine ⟨e,pe,?_⟩
  intro s hs hs₀
  obtain ⟨d,upper,v,tune⟩ := next s hs hs₀
  refine ⟨d,upper,v,?_⟩
  intro δ hδ small
  obtain ⟨p,w,r,m,o,f₀⟩ := tune δ hδ small
  exact ⟨p,w,r,m,o,moves u₀ hu (low.trans (min_le_right _ _)) r o.choice.inner,
    fun t J => f₀ _ _ t J (patchPrize_pos o.choice.inner)⟩

#print axioms trace_tests
end Tent

end YMCS.Level.PureGuard
