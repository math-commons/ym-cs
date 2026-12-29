import LevelEnergyTrial
/-!
# Simultaneous fine and coarse phase allowances at arbitrarily large levels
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
variable {m d n₀ j b₀ : ℕ} {v w p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

variable {w ξ D₁ τ : ℝ}
namespace Joint
open Tent
variable {L₀ : ℝ}
variable {src : Setup γ P a h s δ p w r u₀ d m L₀ z t J ρ η ξ σ p₀ D₁ τ E}
open YMCS.Marked.InfiniteBox
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open YMCS.Marked.XJ.Match.Compatible


theorem field_levels (moves : MovesAt P L h u₀ r)
    (c : Buffered P a h s δ p w r u₀ d m)
    (bill : Bill P h (patchCount r L) z (patchPrize r))
    (choices : InnerLevels P a h s δ p w r u₀ d m (patchCount r L) z (patchPrize r)
      (changeCost (patchCount r L) t J))
    (rates : Rates P h ρ J t η ξ p₀) (hs : 0 < s) (hh : 0 < h) (ht : 0 < t)
    (q₀ : Ratio D₁) (hτ : 0 < τ) (enough : 8*τ^2 ≤ p₀.K)
    (nest : s ≤ outer u₀) (fee : 49 ≤ p₀.C) (sm : p₀.κ+2*p₀.c^2 ≤ 1/2) :
    ∃ σ₀ θ₀ : ℝ, 0 < σ₀ ∧ 0 < θ₀ ∧
    ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ θ, 0 < θ → θ ≤ θ₀ → ∀ D, 0 < D → 8*θ ≤ D*t → ∀ E, 0 < E →
      ∃ᶠ k : ℕ in atTop, ∃ g : Grid D θ k l.val,
        Delayed P a h s δ p w r σ d g.scheme k ∧ StopControl l k s r g.scheme ∧
        Joined g s h σ d ∧ ∃ V : ℝ, 0 < V ∧ Canonical.Family l 1 (k:ℤ) V ∧
          ∃ e : Trial l k, Shared e V ∧
            ((∃ᶠ n in atTop, Criteria g P a h s δ p w r d ht J ρ p₀ D₁ τ E n) →
              Constructed k ∧ (e.sees → GapAt k (2*k))) := by
  obtain ⟨σ₀,θ₀,pσ,pθ,f₀⟩ := Tent.levels choices rates hs hh
  obtain ⟨a₁,p₁,band⟩ := p₀.band
  refine ⟨σ₀,min θ₀ a₁,pσ,lt_min pθ p₁,?_⟩
  intro σ hσ x θ hθ y D hD large E hE
  obtain ⟨y₁,y₂⟩ := le_min_iff.mp y
  have fine₁ := (band θ hθ y₂).funded hθ hD l c.choice.inner hσ (d+1)
  apply ((f₀ σ hσ x θ hθ y₁ D hD large E hE).and_eventually
    ((high (patchPeriod r L) hD hθ).and fine₁)).mono
  rintro k ⟨⟨g,fund,cost,budget,ready,guard,delay,stop,joint⟩,room,input⟩
  have cfg : Setup g P a h s δ p w r u₀ d m L z t J ρ η ξ σ p₀ D₁ τ E :=
    ⟨q₀,hτ,enough,moves,room,c,nest,bill,rates,ready,guard,fund,cost,input g,budget⟩
  exact ⟨g,delay,stop,joint,cfg.trial joint fee sm ht⟩

#print axioms field_levels

end Joint

end YMCS.Level.PureGuard
